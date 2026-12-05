/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Bytes

/-!
# Spec: Initial secrets, packet protection keys and the Retry Integrity Tag

RFC 9001 §5.1, §5.2, §5.8 and §6.1 (key update secret), with the QUIC version 2 values of
RFC 9369 §3.1 and §3.3. `HKDF-Expand-Label` is TLS 1.3's (RFC 9846 §7.1, unchanged from
RFC 8446 §7.1). HKDF and AEAD_AES_128_GCM are opaque functions: the theorems are about which
inputs reach them, byte for byte, not about cryptographic strength.
-/

namespace Quic9002.Spec

/-- TLS 1.3 `HkdfLabel` (RFC 9846 §7.1): `uint16 length`, `opaque label<7..255> = "tls13 " +
Label`, `opaque context<0..255> = Context`. This is TLS's encoding for a `Label` of 1 to 249
bytes and a `Context` of at most 255 bytes, which every QUIC label and context satisfies.
Outside that domain TLS defines no encoding; here a length above 255 wraps. -/
def hkdfLabel (length : UInt16) (label context : List UInt8) : List UInt8 :=
  let full := ascii ['t', 'l', 's', '1', '3', ' '] ++ label
  be16 length ++ [full.length.toUInt8] ++ full ++ [context.length.toUInt8] ++ context

/-- HKDF (RFC 5869) as opaque functions: `extract salt ikm` and `expand prk info length`. -/
structure Hkdf where
  /-- `HKDF-Extract(salt, IKM)`. -/
  extract : List UInt8 → List UInt8 → List UInt8
  /-- `HKDF-Expand(PRK, info, L)`. -/
  expand : List UInt8 → List UInt8 → Nat → List UInt8

/-- `HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel,
Length)`. -/
def Hkdf.expandLabel (H : Hkdf) (secret label context : List UInt8) (length : UInt16) :
    List UInt8 :=
  H.expand secret (hkdfLabel length label context) length.toNat

/-- The per-version constants of RFC 9001 and RFC 9369. -/
structure VersionParams where
  /-- The initial salt (RFC 9001 §5.2, RFC 9369 §3.3.1). -/
  salt : List UInt8
  /-- The packet protection key label (RFC 9001 §5.1, RFC 9369 §3.3.2). -/
  keyLabel : List UInt8
  /-- The packet protection IV label. -/
  ivLabel : List UInt8
  /-- The header protection key label. -/
  hpLabel : List UInt8
  /-- The key update label (RFC 9001 §6.1). -/
  kuLabel : List UInt8
  /-- The Retry Integrity Tag key (RFC 9001 §5.8, RFC 9369 §3.3.3). -/
  retryKey : List UInt8
  /-- The Retry Integrity Tag nonce. -/
  retryNonce : List UInt8
  deriving DecidableEq, Repr

/-- QUIC version 1 (RFC 9000 §15). -/
def version1 : UInt32 := 0x00000001
/-- QUIC version 2 (RFC 9369 §3.1). -/
def version2 : UInt32 := 0x6b3343cf

/-- Version 1: salt (RFC 9001 §5.2), labels (§5.1, §6.1), Retry key and nonce (§5.8). -/
def v1 : VersionParams where
  salt := [0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17,
           0x9a, 0xe6, 0xa4, 0xc8, 0x0c, 0xad, 0xcc, 0xbb, 0x7f, 0x0a]
  keyLabel := ascii ['q', 'u', 'i', 'c', ' ', 'k', 'e', 'y']
  ivLabel := ascii ['q', 'u', 'i', 'c', ' ', 'i', 'v']
  hpLabel := ascii ['q', 'u', 'i', 'c', ' ', 'h', 'p']
  kuLabel := ascii ['q', 'u', 'i', 'c', ' ', 'k', 'u']
  retryKey := [0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a,
               0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e]
  retryNonce := [0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb]

/-- Version 2: salt (RFC 9369 §3.3.1), labels (§3.3.2), Retry key and nonce (§3.3.3). -/
def v2 : VersionParams where
  salt := [0x0d, 0xed, 0xe3, 0xde, 0xf7, 0x00, 0xa6, 0xdb, 0x81, 0x93,
           0x81, 0xbe, 0x6e, 0x26, 0x9d, 0xcb, 0xf9, 0xbd, 0x2e, 0xd9]
  keyLabel := ascii ['q', 'u', 'i', 'c', 'v', '2', ' ', 'k', 'e', 'y']
  ivLabel := ascii ['q', 'u', 'i', 'c', 'v', '2', ' ', 'i', 'v']
  hpLabel := ascii ['q', 'u', 'i', 'c', 'v', '2', ' ', 'h', 'p']
  kuLabel := ascii ['q', 'u', 'i', 'c', 'v', '2', ' ', 'k', 'u']
  retryKey := [0x8f, 0xb4, 0xb0, 0x1b, 0x56, 0xac, 0x48, 0xe2,
               0x60, 0xfb, 0xcb, 0xce, 0xad, 0x7c, 0xcc, 0x92]
  retryNonce := [0xd8, 0x69, 0x69, 0xbc, 0x2d, 0x7c, 0x6d, 0x99, 0x90, 0xef, 0xb0, 0x4a]

/-- The constants for a wire version, if the RFCs define them. -/
def params (version : UInt32) : Option VersionParams :=
  if version = version1 then some v1 else if version = version2 then some v2 else none

/-- Which endpoint protects the packet. -/
inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

/-- RFC 9001 §5.2 labels; RFC 9369 §3.3.2 leaves them unchanged. -/
def Side.label : Side → List UInt8
  | .client => ascii ['c', 'l', 'i', 'e', 'n', 't', ' ', 'i', 'n']
  | .server => ascii ['s', 'e', 'r', 'v', 'e', 'r', ' ', 'i', 'n']

/-- Packet protection key, IV and header protection key. -/
structure Keys where
  /-- The packet protection key. -/
  key : List UInt8
  /-- The packet protection IV. -/
  iv : List UInt8
  /-- The header protection key. -/
  hp : List UInt8
  deriving DecidableEq, Repr

/-- RFC 9001 §5.2: `initial_secret = HKDF-Extract(initial_salt, client_dst_connection_id)`,
then `HKDF-Expand-Label(initial_secret, "client in" | "server in", "", Hash.length)` with
SHA-256 (`Hash.length` = 32). -/
def initialSecret (H : Hkdf) (p : VersionParams) (dcid : List UInt8) (side : Side) :
    List UInt8 :=
  H.expandLabel (H.extract p.salt dcid) side.label [] 32

/-- RFC 9001 §5.1 for AEAD_AES_128_GCM with AES header protection: 16-byte key, 12-byte IV,
16-byte header protection key, each with a zero-length context. -/
def packetKeys (H : Hkdf) (p : VersionParams) (secret : List UInt8) : Keys where
  key := H.expandLabel secret p.keyLabel [] 16
  iv := H.expandLabel secret p.ivLabel [] 12
  hp := H.expandLabel secret p.hpLabel [] 16

/-- Initial packet protection keys (RFC 9001 §5.2 with §5.1). -/
def initialKeys (H : Hkdf) (p : VersionParams) (dcid : List UInt8) (side : Side) : Keys :=
  packetKeys H p (initialSecret H p dcid side)

/-- RFC 9001 §6.1: `secret_<n+1> = HKDF-Expand-Label(secret_<n>, "quic ku", "",
Hash.length)`, with `Hash.length` the negotiated hash's output length (32 for SHA-256, 48 for
SHA-384). -/
def nextSecret (H : Hkdf) (p : VersionParams) (hashLength : Nat) (secret : List UInt8) :
    List UInt8 :=
  H.expandLabel secret p.kuLabel [] hashLength.toUInt16

/-- RFC 9001 §5.8 Figure 8 after the ODCID: the transmitted Retry packet without its tag
(first byte, Version, DCID Len, DCID, SCID Len, SCID, Retry Token). -/
def retryWithoutTag (firstByte : UInt8) (version : UInt32) (dcid scid token : List UInt8) :
    List UInt8 :=
  [firstByte] ++ be32 version ++ [dcid.length.toUInt8] ++ dcid ++ [scid.length.toUInt8] ++
    scid ++ token

/-- RFC 9001 §5.8: the Retry pseudo-packet prepends ODCID Length (8 bits) and the Original
Destination Connection ID to the Retry packet without its tag. -/
def retryPseudoPacket (odcid retryNoTag : List UInt8) : List UInt8 :=
  [odcid.length.toUInt8] ++ odcid ++ retryNoTag

/-- AEAD_AES_128_GCM as an opaque function: `seal key nonce aad plaintext` is ciphertext
followed by the 16-byte tag. -/
abbrev Seal := List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8

/-- RFC 9001 §5.8: the Retry Integrity Tag is AEAD_AES_128_GCM with the version's fixed key
and nonce, an empty plaintext and the pseudo-packet as associated data. -/
def retryIntegrityTag (aeadSeal : Seal) (p : VersionParams) (pseudo : List UInt8) :
    List UInt8 :=
  aeadSeal p.retryKey p.retryNonce pseudo []

end Quic9002.Spec
