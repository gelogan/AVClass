/**
 * RTMP 握手主函数
 * @param r RTMP 连接句柄
 * @param FP9HandShake 是否强制尝试复杂握手
 * @return TRUE 成功, FALSE 失败
 */
static int
HandShake(RTMP * r, int FP9HandShake)
{
  int i, offalg = 0;
  int dhposClient = 0;      // 客户端 DH 公钥偏移位置
  int digestPosClient = 0;  // 客户端 摘要 (Digest) 偏移位置
  
  // 检查是否需要加密 (RTMPE 特性)
  int encrypted = r->Link.protocol & RTMP_FEATURE_ENC;
 
  RC4_handle keyIn = 0;
  RC4_handle keyOut = 0;
 
  int32_t *ip;
  uint32_t uptime;
 
  /* * RTMP 数据包说明：
   * clientbuf 预留 1 字节放 C0，后面 1536 字节放 C1
   * clientsig 指向 C1 的起始地址
   */
  uint8_t clientbuf[RTMP_SIG_SIZE + 4], *clientsig = clientbuf + 4;
  uint8_t serversig[RTMP_SIG_SIZE], client2[RTMP_SIG_SIZE], *reply;
  uint8_t type;
  getoff *getdh = NULL, *getdig = NULL;
 
  // 逻辑判断：如果要求加密或包含 SWF 验证，则必须使用 FP9 复杂握手
  if (encrypted || r->Link.SWFSize)
    FP9HandShake = TRUE;
  else
    FP9HandShake = FALSE;
 
  r->Link.rc4keyIn = r->Link.rc4keyOut = 0;
 
  /* --- 构造 C0 字段 (1字节) --- */
  if (encrypted)
    {
      clientsig[-1] = 0x06; /* 0x06 代表 RTMPE，0x08 也是加密的一种 */
      offalg = 1;           // 偏移量算法选择
    }
  else
    {
      clientsig[-1] = 0x03; /* 0x03 代表标准的 RTMP 协议 */
    }
 
  /* --- 构造 C1 字段 (1536字节) --- */
  // 1. C1 前4字节：时间戳 (Big Endian)
  uptime = htonl(RTMP_GetTime());
  memcpy(clientsig, &uptime, 4);
 
  // 2. C1 第5-8字节：Flash Player 版本号
  if (FP9HandShake)
    {
      if (encrypted) {
        clientsig[4] = 128; clientsig[6] = 3; // 对应 RTMPE 的伪版本
      } else {
        clientsig[4] = 10;  clientsig[6] = 45; // 对应 Flash 10.0.45.2
      }
      clientsig[5] = 0;
      clientsig[7] = 2;
 
      // 获取寻找 Digest 和 DH 位置的函数指针
      getdig = digoff[offalg];
      getdh  = dhoff[offalg];
    }
  else
    {
      // 简单握手：这 4 字节直接置 0
      memset(&clientsig[4], 0, 4);
    }
 
  // 3. C1 剩余部分：填充随机数
#ifdef _DEBUG
  memset(clientsig + 8, 0, RTMP_SIG_SIZE - 8); // 调试模式下置零方便抓包对比
#else
  ip = (int32_t *)(clientsig + 8);
  for (i = 2; i < RTMP_SIG_SIZE / 4; i++)
    *ip++ = rand(); // 生成伪随机数填充
#endif
 
  /* --- 复杂握手核心：计算摘要和 DH 公钥 --- */
  if (FP9HandShake)
    {
      if (encrypted)
        {
          /* 初始化 Diffie-Hellman 1024位密钥交换 */
          r->Link.dh = DHInit(1024);
          dhposClient = getdh(clientsig, RTMP_SIG_SIZE); // 随机查找公钥存放位置
          DHGenerateKey((DH *)r->Link.dh);
          DHGetPublicKey((DH *)r->Link.dh, &clientsig[dhposClient], 128); // 写入公钥
        }
 
      // 计算报文摘要并写入 C1，证明自己是“正版”Flash 客户端
      digestPosClient = getdig(clientsig, RTMP_SIG_SIZE);
      CalculateDigest(digestPosClient, clientsig, GenuineFPKey, 30, &clientsig[digestPosClient]);
    }
 
  /* --- 第一次交换：发送 C0+C1，接收 S0+S1 --- */
  r->dlg->AppendCInfo("发送握手数据 C0+C1");
  if (!WriteN(r, (char *)clientsig - 1, RTMP_SIG_SIZE + 1)) return FALSE;
 
  // 读取 S0 (1字节版本响应)
  if (ReadN(r, (char *)&type, 1) != 1) return FALSE;
  r->dlg->AppendCInfo("接收握手数据 S0");
 
  // 读取 S1 (1536字节服务端随机序列)
  r->dlg->AppendCInfo("接收握手数据 S1");
  if (ReadN(r, (char *)serversig, RTMP_SIG_SIZE) != RTMP_SIG_SIZE) return FALSE;
 
  // 解析服务端返回的时间和 FMS 版本
  memcpy(&uptime, serversig, 4);
  uptime = ntohl(uptime);
 
  // 如果服务端不支持复杂握手（返回版本为0），降级回简单握手
  if (FP9HandShake && type == 3 && !serversig[4])
    FP9HandShake = FALSE;
 
  /* --- 验证服务端 S1 报文 --- */
  if (FP9HandShake)
    {
      uint8_t digestResp[SHA256_DIGEST_LENGTH];
      uint8_t *signatureResp = NULL;
 
      // 验证服务端返回的 Digest 是否合法（使用 GenuineFMSKey）
      int digestPosServer = getdig(serversig, RTMP_SIG_SIZE);
      if (!VerifyDigest(digestPosServer, serversig, GenuineFMSKey, 36))
        {
          // 如果失败，尝试另一种偏移量算法（RTMP 协议的不同子版本）
          offalg ^= 1;
          getdig = digoff[offalg];
          getdh  = dhoff[offalg];
          digestPosServer = getdig(serversig, RTMP_SIG_SIZE);
          if (!VerifyDigest(digestPosServer, serversig, GenuineFMSKey, 36))
            return FALSE; // 无法验证服务器，可能不是正版 FMS
        }
 
      /* 如果是加密连接，计算共享密钥并初始化 RC4 */
      if (encrypted)
        {
          uint8_t secretKey[128] = { 0 };
          int dhposServer = getdh(serversig, RTMP_SIG_SIZE);
          DHComputeSharedSecretKey((DH *)r->Link.dh, &serversig[dhposServer], 128, secretKey);
          
          // 使用 DH 算出的共享密钥初始化 RC4 加密/解密上下文
          InitRC4Encryption(secretKey, &serversig[dhposServer], &clientsig[dhposClient], &keyIn, &keyOut);
        }
 
      /* --- 构造 C2 报文 --- */
      reply = client2;
      ip = (int32_t *)reply;
      for (i = 0; i < RTMP_SIG_SIZE / 4; i++) *ip++ = rand(); // 填充随机数
 
      // 计算 C2 的 HMAC 签名（基于 S1 的摘要和 GenuineFPKey）
      signatureResp = reply + RTMP_SIG_SIZE - SHA256_DIGEST_LENGTH;
      HMACsha256(&serversig[digestPosServer], SHA256_DIGEST_LENGTH, GenuineFPKey, sizeof(GenuineFPKey), digestResp);
      HMACsha256(reply, RTMP_SIG_SIZE - SHA256_DIGEST_LENGTH, digestResp, SHA256_DIGEST_LENGTH, signatureResp);
    }
  else
    {
      // 简单握手：C2 直接等于 S1 的拷贝（Echo）
      reply = serversig;
    }
 
  /* --- 第二次交换：发送 C2，接收 S2 --- */
  r->dlg->AppendCInfo("发送握手数据 C2");
  if (!WriteN(r, (char *)reply, RTMP_SIG_SIZE)) return FALSE;
 
  r->dlg->AppendCInfo("读取握手数据 S2");
  if (ReadN(r, (char *)serversig, RTMP_SIG_SIZE) != RTMP_SIG_SIZE) return FALSE;
 
  /* --- 最终验证 S2 --- */
  if (FP9HandShake)
    {
      uint8_t signature[SHA256_DIGEST_LENGTH];
      uint8_t digest[SHA256_DIGEST_LENGTH];
 
      // 客户端再次计算 S2 应该有的签名，并与收到的进行比对
      HMACsha256(&clientsig[digestPosClient], SHA256_DIGEST_LENGTH, GenuineFMSKey, sizeof(GenuineFMSKey), digest);
      HMACsha256(serversig, RTMP_SIG_SIZE - SHA256_DIGEST_LENGTH, digest, SHA256_DIGEST_LENGTH, signature);
 
      if (memcmp(signature, &serversig[RTMP_SIG_SIZE - SHA256_DIGEST_LENGTH], SHA256_DIGEST_LENGTH) != 0)
        {
          RTMP_Log(RTMP_LOGWARNING, "Server not genuine Adobe!"); // 签名不匹配
          return FALSE;
        }
 
      // 如果是加密连接，正式开启 RC4 流加密
      if (encrypted)
        {
          r->Link.rc4keyIn = keyIn;
          r->Link.rc4keyOut = keyOut;
          // 通过加密一些数据来同步/更新密钥流
          uint8_t buff[RTMP_SIG_SIZE];
          if (r->Link.rc4keyIn) RC4_encrypt((RC4_KEY *)r->Link.rc4keyIn, RTMP_SIG_SIZE, buff);
          if (r->Link.rc4keyOut) RC4_encrypt((RC4_KEY *)r->Link.rc4keyOut, RTMP_SIG_SIZE, buff);
        }
    }
  else
    {
      // 简单握手验证：S2 必须等于原始 C1
      r->dlg->AppendCInfo("比较握手数据签名");
      if (memcmp(serversig, clientsig, RTMP_SIG_SIZE) != 0)
        {
          RTMP_Log(RTMP_LOGWARNING, "client signature does not match!");
        }
    }
 
  r->dlg->AppendCInfo("握手成功");
  RTMP_Log(RTMP_LOGDEBUG, "Handshaking finished....");
  return TRUE;
}
