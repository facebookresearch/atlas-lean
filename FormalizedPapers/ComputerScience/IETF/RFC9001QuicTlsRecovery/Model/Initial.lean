/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/handshake/HandshakeLayer.h`, `quic/handshake/HandshakeLayer.cpp`, `quic/handshake/CryptoFactory.cpp`, `quic/fizz/handshake/FizzCryptoFactory.cpp`, `quic/fizz/handshake/FizzRetryIntegrityTagGenerator.cpp` and `quic/codec/QuicPacketBuilder.cpp` from mvfst (https://github.com/meta/mvfst), commit `a53d98a904db82930a35cb0832313aec15e414e0`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

- `fizz/crypto/Crypto.h`, `fizz/record/Types.h`, `fizz/record/Types-inl.h`, `fizz/crypto/KeyDerivation.cpp`, `fizz/client/handshake/FizzClientHandshake.cpp` and `fizz/server/handshake/FizzServerHandshake.cpp` from Fizz (https://github.com/facebookincubator/fizz), commit `b5e2f12e37a62dd7982c00b921bf69753aafa1bb`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Spec.Initial

/-!
# mvfst model: Initial secrets, key update secrets and the Retry Integrity Tag

Transcribed from mvfst `quic/handshake/HandshakeLayer.{h,cpp}`,
`quic/handshake/CryptoFactory.cpp`, `quic/fizz/handshake/FizzCryptoFactory.cpp`,
`quic/fizz/handshake/FizzRetryIntegrityTagGenerator.cpp`, the `PseudoRetryPacketBuilder` and
`encodeLongHeaderHelper` of `quic/codec/QuicPacketBuilder.cpp` and `getNextTrafficSecret` of
the Fizz client and server handshakes, plus Fizz's `expandLabel`, `encodeHkdfLabel` and
`createIV` (revisions are named in the credit block above). HKDF and AES-128-GCM are the
spec's opaque functions, shared by both sides; mvfst's Initial derivations use SHA-256
(`TLS_AES_128_GCM_SHA256`), which the model assumes by passing the same opaque HKDF.
-/

namespace Quic9002.Mvfst

open Quic9002.Spec (Hkdf Keys Side Seal)

/-! `enum class QuicVersion : uint32_t` (QuicConstants.h:416-441), as wire values. Each
definition is its enumerator's name in lowerCamelCase, as the naming linter requires; its
docstring names the enumerator. -/
namespace QuicVersion
/-- `QuicVersion::VERSION_NEGOTIATION`: the version field of a Version Negotiation packet (RFC 9000 §17.2.1). -/
def versionNegotiation : UInt32 := 0x00000000
/-- `QuicVersion::MVFST`. -/
def mvfst : UInt32 := 0xfaceb002
/-- `QuicVersion::QUIC_V1`: QUIC version 1 (RFC 9000 §15). -/
def quicV1 : UInt32 := 0x00000001
/-- `QuicVersion::QUIC_V1_ALIAS`. -/
def quicV1Alias : UInt32 := 0xfaceb003
/-- `QuicVersion::QUIC_V1_ALIAS2`. -/
def quicV1Alias2 : UInt32 := 0xfaceb004
/-- `QuicVersion::MVFST_EXPERIMENTAL`. -/
def mvfstExperimental : UInt32 := 0xfaceb00e
/-- `QuicVersion::MVFST_ALIAS`. -/
def mvfstAlias : UInt32 := 0xfaceb010
/-- `QuicVersion::MVFST_INVALID`. -/
def mvfstInvalid : UInt32 := 0xfaceb00f
/-- `QuicVersion::MVFST_EXPERIMENTAL2`. -/
def mvfstExperimental2 : UInt32 := 0xfaceb011
/-- `QuicVersion::MVFST_EXPERIMENTAL3`. -/
def mvfstExperimental3 : UInt32 := 0xfaceb013
/-- `QuicVersion::MVFST_EXPERIMENTAL4`. -/
def mvfstExperimental4 : UInt32 := 0xfaceb014
/-- `QuicVersion::MVFST_EXPERIMENTAL5`. -/
def mvfstExperimental5 : UInt32 := 0xfaceb015
/-- `QuicVersion::MVFST_PRIMING`. -/
def mvfstPriming : UInt32 := 0xfacefeed
/-- `QuicVersion::SCONE_VERSION_1`. -/
def sconeVersion1 : UInt32 := 0x6f7dc0fd
/-- `QuicVersion::SCONE_VERSION_2`. -/
def sconeVersion2 : UInt32 := 0xef7dc0fd

/-- Every enumerator. -/
def all : List UInt32 :=
  [versionNegotiation, mvfst, quicV1, quicV1Alias, quicV1Alias2, mvfstExperimental,
   mvfstAlias, mvfstInvalid, mvfstExperimental2, mvfstExperimental3, mvfstExperimental4,
   mvfstExperimental5, mvfstPriming, sconeVersion1, sconeVersion2]
end QuicVersion

open QuicVersion in
/-- The allowlist of `filterSupportedVersions` (QuicConstants.cpp:86-106), which keeps these
versions of a caller's list in its order; a server also checks priming
(QuicServerWorker.cpp:348-361). -/
def supportedVersions : List UInt32 :=
  [mvfst, quicV1, quicV1Alias, quicV1Alias2, mvfstInvalid, mvfstExperimental,
   mvfstExperimental4, mvfstExperimental5, mvfstAlias, mvfstPriming]

/-- `kQuicDraft23Salt` (HandshakeLayer.h:71-72). -/
def kQuicDraft23Salt : List UInt8 :=
  [0xc3, 0xee, 0xf7, 0x12, 0xc7, 0x2e, 0xbb, 0x5a, 0x11, 0xa7,
   0xd2, 0x43, 0x2b, 0xb4, 0x63, 0x65, 0xbe, 0xf9, 0xf5, 0x02]
/-- `kQuicV1Salt` (HandshakeLayer.h:75-76). -/
def kQuicV1Salt : List UInt8 :=
  [0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17,
   0x9a, 0xe6, 0xa4, 0xc8, 0x0c, 0xad, 0xcc, 0xbb, 0x7f, 0x0a]
/-- `kQuicExperimentalSalt` (HandshakeLayer.h:77-78). -/
def kQuicExperimentalSalt : List UInt8 :=
  [0xca, 0x6b, 0x74, 0xa5, 0xce, 0x82, 0xfc, 0x04, 0x43, 0x6b,
   0xf2, 0xea, 0x75, 0xe7, 0x8c, 0x56, 0xc8, 0xc0, 0x8d, 0x24]

open QuicVersion in
/-- `getQuicVersionSalt` (HandshakeLayer.cpp:27-47); its `default:` covers every other value,
enumerator or not. -/
def getQuicVersionSalt (version : UInt32) : List UInt8 :=
  if version = mvfstExperimental4 ∨ version = mvfstExperimental5 then kQuicExperimentalSalt
  else if version = quicV1 ∨ version = quicV1Alias ∨ version = quicV1Alias2 ∨
      version = mvfstPriming then kQuicV1Salt
  else kQuicDraft23Salt

/-- `kQuicKeyLabel`, "quic key" (HandshakeLayer.h:18-21 holds this label and the next three). -/
def kQuicKeyLabel : List UInt8 := ascii ['q', 'u', 'i', 'c', ' ', 'k', 'e', 'y']
/-- `kQuicIVLabel`, "quic iv". -/
def kQuicIVLabel : List UInt8 := ascii ['q', 'u', 'i', 'c', ' ', 'i', 'v']
/-- `kQuicPNLabel`, "quic hp". -/
def kQuicPNLabel : List UInt8 := ascii ['q', 'u', 'i', 'c', ' ', 'h', 'p']
/-- `kQuicKULabel`, "quic ku". -/
def kQuicKULabel : List UInt8 := ascii ['q', 'u', 'i', 'c', ' ', 'k', 'u']
/-- `kClientInitialLabel`, "client in" (HandshakeLayer.h:80-81 holds it and the next). -/
def kClientInitialLabel : List UInt8 := ascii ['c', 'l', 'i', 'e', 'n', 't', ' ', 'i', 'n']
/-- `kServerInitialLabel`, "server in". -/
def kServerInitialLabel : List UInt8 := ascii ['s', 'e', 'r', 'v', 'e', 'r', ' ', 'i', 'n']

/-- Fizz `kHkdfLabelPrefix` (fizz/record/Types.h:23). -/
def kHkdfLabelPrefix : List UInt8 := ascii ['t', 'l', 's', '1', '3', ' ']

/-- Fizz `encodeHkdfLabel` (fizz/record/Types-inl.h:645-667): `uint16` length, then
`writeBuf<uint8_t>` of prefix ‖ label and of the hash value. `writeBuf` converts lengths with
the checked `folly::to<uint8_t>` (Types-inl.h:195-204), which throws from 256 on; the model
truncates, so it is exact for lengths below 256 (every QUIC label). -/
def encodeHkdfLabel (length : UInt16) (label hashValue labelPrefix : List UInt8) :
    List UInt8 :=
  be16 length ++ [(labelPrefix ++ label).length.toUInt8] ++ (labelPrefix ++ label) ++
    [hashValue.length.toUInt8] ++ hashValue

/-- `KeyDerivationImpl::expandLabel` (fizz/crypto/KeyDerivation.cpp:14-28). -/
def expandLabel (H : Hkdf) (secret label hashValue : List UInt8) (length : UInt16) :
    List UInt8 :=
  H.expand secret (encodeHkdfLabel length label hashValue kHkdfLabelPrefix) length.toNat

/-- `FizzCryptoFactory::makeInitialTrafficSecret` (FizzCryptoFactory.cpp:18-45): SHA-256
key deriver, `hkdfExtract(salt, connId)`, then `expandLabel(..., label, "",
Sha256::HashLen)`. -/
def makeInitialTrafficSecret (H : Hkdf) (label dcid : List UInt8) (version : UInt32) :
    List UInt8 :=
  expandLabel H (H.extract (getQuicVersionSalt version) dcid) label [] 32

/-- `makeInitialAead` (FizzCryptoFactory.cpp:47-97): AES-128-GCM key (`keyLength()` 16) and
IV (`ivLength()` 12). -/
def makeInitialAead (H : Hkdf) (label dcid : List UInt8) (version : UInt32) :
    List UInt8 × List UInt8 :=
  let secret := makeInitialTrafficSecret H label dcid version
  (expandLabel H secret kQuicKeyLabel [] 16, expandLabel H secret kQuicIVLabel [] 12)

/-- `makePacketNumberCipher(baseSecret)` (FizzCryptoFactory.cpp:99-129): AES-128 header
protection key (`keyLength()` 16). -/
def makePacketNumberCipherKey (H : Hkdf) (baseSecret : List UInt8) : List UInt8 :=
  expandLabel H baseSecret kQuicPNLabel [] 16

/-- `CryptoFactory::get{Client,Server}InitialCipher` and `make{Client,Server}InitialHeaderCipher`
(CryptoFactory.cpp:14-76): the Initial keys of one side. -/
def initialKeys (H : Hkdf) (dcid : List UInt8) (version : UInt32) (side : Side) : Keys :=
  let label := match side with
    | .client => kClientInitialLabel
    | .server => kServerInitialLabel
  let aead := makeInitialAead H label dcid version
  { key := aead.1, iv := aead.2,
    hp := makePacketNumberCipherKey H (makeInitialTrafficSecret H label dcid version) }

/-- `getNextTrafficSecret` (FizzClientHandshake.cpp:272-296, FizzServerHandshake.cpp:130-148):
`expandLabel(secret, kQuicKULabel, "", secret.size())`. -/
def getNextTrafficSecret (H : Hkdf) (secret : List UInt8) : List UInt8 :=
  expandLabel H secret kQuicKULabel [] secret.length.toUInt16

/-- `retryPacketKey` (FizzRetryIntegrityTagGenerator.cpp:17-23). -/
def retryPacketKey (version : UInt32) : List UInt8 :=
  if version = QuicVersion.quicV1 then
    [0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e]
  else
    [0xcc, 0xce, 0x18, 0x7e, 0xd0, 0x9a, 0x09, 0xd0, 0x57, 0x28, 0x15, 0x5a, 0x6c, 0xb9, 0x6b, 0xe1]

/-- `retryPacketNonce` (FizzRetryIntegrityTagGenerator.cpp:26-32). -/
def retryPacketNonce (version : UInt32) : List UInt8 :=
  if version = QuicVersion.quicV1 then
    [0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb]
  else
    [0xe5, 0x49, 0x30, 0xf9, 0x7f, 0x21, 0x36, 0xf0, 0x53, 0x0a, 0x8c, 0x1c]

/-- Big-endian bytes of a 64-bit value. -/
def be64 (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
   (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- Fizz `createIV` (fizz/crypto/aead/CryptoUtil.h:21-41): the IV with its last 8 bytes
XORed with the big-endian sequence number. -/
def createIV (seqNum : UInt64) (trafficIvKey : List UInt8) : List UInt8 :=
  let prefixLength := trafficIvKey.length - 8
  trafficIvKey.take prefixLength ++ xorPrefix 8 (trafficIvKey.drop prefixLength) (be64 seqNum)

/-- `FizzRetryIntegrityTagGenerator::getRetryIntegrityTag` (FizzRetryIntegrityTagGenerator.cpp:
34-56): AES-128-GCM with the version's key and IV, `encrypt(empty plaintext, aad =
pseudoRetryPacket, seqNum = 0)`. -/
def getRetryIntegrityTag (aeadSeal : Seal) (version : UInt32) (pseudoRetryPacket : List UInt8) :
    List UInt8 :=
  aeadSeal (retryPacketKey version) (createIV 0 (retryPacketNonce version)) pseudoRetryPacket []

/-- `PseudoRetryPacketBuilder::writePseudoRetryPacket` (QuicPacketBuilder.cpp:353-401): ODCID
length and ODCID, initial byte, version (big-endian `uint32_t`), DCID length and DCID, SCID
length and SCID, token. Connection IDs are at most 20 bytes (`ConnectionId`). -/
def pseudoRetryPacket (initialByte : UInt8) (sourceConnectionId destinationConnectionId
    originalDestinationConnectionId : List UInt8) (version : UInt32) (token : List UInt8) :
    List UInt8 :=
  [originalDestinationConnectionId.length.toUInt8] ++ originalDestinationConnectionId ++
    [initialByte] ++ be32 version ++
    [destinationConnectionId.length.toUInt8] ++ destinationConnectionId ++
    [sourceConnectionId.length.toUInt8] ++ sourceConnectionId ++ token

/-- `kHeaderFormMask | LongHeader::kFixedBitMask | (Retry << kTypeShift)`: the first byte the
server uses for both the pseudo-packet (QuicServerWorker.cpp:1368-1370) and the Retry packet
(`encodeLongHeaderHelper`, QuicPacketBuilder.cpp:27-39, which leaves the low bits zero for
Retry). Values from Types.h:44, 1005, 1011-1017. -/
def retryInitialByte : UInt8 :=
  let kHeaderFormMask : UInt8 := 0x80
  let kFixedBitMask : UInt8 := 0x40
  let retryType : UInt8 := 0x3
  kHeaderFormMask ||| kFixedBitMask ||| (retryType <<< (4 : UInt8))

end Quic9002.Mvfst
