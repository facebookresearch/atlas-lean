/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `fizz/crypto/hpke/Hkdf.h`, `fizz/crypto/hpke/Hkdf.cpp`, `fizz/crypto/hpke/Hpke.h`, `fizz/crypto/hpke/Hpke.cpp`, `fizz/crypto/hpke/Context.h`, `fizz/crypto/hpke/Context.cpp`, `fizz/crypto/hpke/DHKEM.h`, `fizz/crypto/hpke/DHKEM.cpp`, `fizz/crypto/hpke/Utils.h`, `fizz/crypto/hpke/Utils.cpp` and `fizz/protocol/ech/Encryption.cpp` from Fizz (https://github.com/facebookincubator/fizz), commit `b5e2f12e37a62dd7982c00b921bf69753aafa1bb`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Model.FizzHkdf
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hpke
import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Model.Initial

/-!
# Fizz HPKE (model)

Transcribed from Fizz's `crypto/hpke/{Hkdf,Hpke,Context,DHKEM,Utils}.{h,cpp}` and Fizz ECH
(`protocol/ech/Encryption.cpp`), the caller that builds a `DHKEM`. `crypto/aead/CryptoUtil.h`'s
`createIV` is not transcribed again: it is `Quic9002.Mvfst.createIV` from `RFC9001QuicTlsRecovery`,
modeled at the same Fizz commit. The credit block above names the revision.

Abstractions: the AEAD is opaque (only the nonce it is given is modeled), key exchange is a
`Spec.Hpke.DhGroup`, and `folly::IOBuf::prependChain` on a chain head appends.
-/

namespace Hkdf.Model.Fizz.Hpke

open Hkdf.Spec.Hpke (Mode KemId KdfId AeadId DhGroup)

/-- `hpke::Hkdf`: a prefix (`Hkdf::v1` uses `"HPKE-v1"`) and the underlying `fizz::Hkdf`. -/
structure Hkdf where
  /-- The label prefix. -/
  pfx : Bytes
  /-- The underlying hash. -/
  hash : HashFn

/-- `Hkdf::v1`. -/
def Hkdf.v1 (h : HashFn) : Hkdf := ⟨utf8 "HPKE-v1", h⟩

/-- `Hkdf::labeledExtract`: `prefix || suiteId || label || ikm`, then `fizz::Hkdf::extract`. -/
def Hkdf.labeledExtract (k : Hkdf) (salt label ikm suiteId : Bytes) : Outcome Bytes :=
  Fizz.extract k.hash salt (k.pfx ++ suiteId ++ label ++ ikm)

/-- `Hkdf::labeledExpand`: rejects `L > (1 << 16) - 1`, writes `uint16_t(L)` big-endian, then
`prefix || suiteId || label || info`, then `fizz::Hkdf::expand`. -/
def Hkdf.labeledExpand (k : Hkdf) (prk label info : Bytes) (L : Nat) (suiteId : Bytes) :
    Outcome Bytes :=
  if 65535 < L then .error (.error "This is greater than the maximum length allowed")
  else Fizz.expand k.hash prk (be L 2 ++ k.pfx ++ suiteId ++ label ++ info) L

/-- `generateHpkeSuiteId(kem, kdf, aead)`: `"HPKE"` then three `detail::write` (big-endian
`uint16_t`). -/
def generateHpkeSuiteId (kem : KemId) (kdf : KdfId) (aead : AeadId) : Bytes :=
  utf8 "HPKE" ++ be kem.code 2 ++ be kdf.code 2 ++ be aead.code 2

/-- `getDHKEMId` (`DHKEM.cpp`): X448 is "not implemented". -/
def getDHKEMId : KemId → Outcome Nat
  | .p256 => .ok 0x0010
  | .p384 => .ok 0x0011
  | .p521 => .ok 0x0012
  | .x25519 => .ok 0x0020
  | .x448 => .error (.error "ke: not implemented")

/-- `generateSuiteId` (`DHKEM.cpp`): `"KEM"` then `writeBE<uint16_t>(kemId)`. -/
def generateKemSuiteId (group : KemId) : Outcome Bytes := do
  let kemId ← getDHKEMId group
  pure (utf8 "KEM" ++ be kemId 2)

/-! ## DHKEM (`DHKEM.cpp`) -/

/-- A `DHKEM`: its group, the `hpke::Hkdf` it was constructed with, and key-exchange
operations (`kex_` holds the ephemeral key on the sender, the static key on the receiver). -/
structure DHKEM (Sk Pk : Type) where
  /-- The KEM. -/
  group : KemId
  /-- The `hpke::Hkdf` the DHKEM uses. -/
  hkdf : Hkdf
  /-- The Diffie-Hellman operations. -/
  G : DhGroup Sk Pk

variable {Sk Pk : Type}

/-- `DHKEM::extractAndExpand`: `eae_prk` under the empty salt, then `shared_secret` with length
`hkdf_->hashLength()`, both with the KEM `suite_id`. -/
def DHKEM.extractAndExpand (d : DHKEM Sk Pk) (dh kemContext : Bytes) : Outcome Bytes := do
  let suiteId ← generateKemSuiteId d.group
  let eaePrk ← d.hkdf.labeledExtract [] (utf8 "eae_prk") dh suiteId
  d.hkdf.labeledExpand eaePrk (utf8 "shared_secret") kemContext d.hkdf.hash.L suiteId

/-- `DHKEM::encap`: `kemContext = enc` then `prependChain(pkR)`. Returns `(sharedSecret, enc)`. -/
def DHKEM.encap (d : DHKEM Sk Pk) (skE : Sk) (pkR : Pk) : Outcome (Bytes × Bytes) := do
  let enc := d.G.serialize (d.G.pk skE)
  let ss ← d.extractAndExpand (d.G.dh skE pkR) (enc ++ d.G.serialize pkR)
  pure (ss, enc)

/-- `DHKEM::decap`. -/
def DHKEM.decap (d : DHKEM Sk Pk) (skR : Sk) (enc : Bytes) (pkE : Pk) : Outcome Bytes :=
  d.extractAndExpand (d.G.dh skR pkE) (enc ++ d.G.serialize (d.G.pk skR))

/-- `DHKEM::authEncap`: `dh->prependChain(authDh)`, then `enc`, `pkR`, the sender's share. -/
def DHKEM.authEncap (d : DHKEM Sk Pk) (skE : Sk) (pkR : Pk) (skS : Sk) : Outcome (Bytes × Bytes) := do
  let enc := d.G.serialize (d.G.pk skE)
  let ss ← d.extractAndExpand (d.G.dh skE pkR ++ d.G.dh skS pkR)
    (enc ++ d.G.serialize pkR ++ d.G.serialize (d.G.pk skS))
  pure (ss, enc)

/-- `DHKEM::authDecap`. -/
def DHKEM.authDecap (d : DHKEM Sk Pk) (skR : Sk) (enc : Bytes) (pkE pkS : Pk) : Outcome Bytes :=
  d.extractAndExpand (d.G.dh skR pkE ++ d.G.dh skR pkS)
    (enc ++ d.G.serialize (d.G.pk skR) ++ d.G.serialize pkS)

/-! ## Key schedule (`Hpke.h`, `Hpke.cpp`) -/

/-- `PskInputs` (its constructor is private: values come from `create`). -/
structure PskInputs where
  /-- The mode given to `create`. -/
  mode : Mode
  /-- The PSK. -/
  psk : Bytes
  /-- The PSK identifier. -/
  id : Bytes

/-- `PskInputs::create`: `VerifyPSKInputs` against the mode given to `create`. -/
def PskInputs.create (mode : Mode) (psk id : Bytes) : Outcome PskInputs :=
  let gotPsk := !psk.isEmpty
  let gotPskId := !id.isEmpty
  if gotPsk != gotPskId then .error (.error "Inconsistent PSK inputs")
  else if gotPsk && (mode == .base || mode == .auth) then
    .error (.error "PSK input provided when not needed")
  else if !gotPsk && (mode == .psk || mode == .authPsk) then
    .error (.error "Missing required PSK input")
  else .ok ⟨mode, psk, id⟩

/-- `KeyScheduleParams`, with `cipher` reduced to its key and IV lengths: `keySchedule`'s final
`params.cipher->setKey` (`Hpke.cpp:104-108`) is assumed to succeed, so the model is the key
derivation. -/
structure KeyScheduleParams where
  /-- The HPKE mode. -/
  mode : Mode
  /-- The KEM shared secret. -/
  sharedSecret : Bytes
  /-- The application info. -/
  info : Bytes
  /-- The PSK inputs, if any. -/
  pskInputs : Option PskInputs
  /-- The labeled KDF. -/
  hkdf : Hkdf
  /-- The HPKE suite identifier. -/
  suiteId : Bytes
  /-- The AEAD key length. -/
  keyLength : Nat
  /-- The AEAD nonce length. -/
  ivLength : Nat
  /-- The initial sequence number. -/
  seqNum : UInt64

/-- What `keySchedule` hands to `HpkeContextImpl`: the AEAD key and IV, the exporter secret,
and the initial sequence number. -/
structure Context where
  /-- The AEAD key. -/
  key : Bytes
  /-- The base nonce. -/
  iv : Bytes
  /-- The exporter secret. -/
  exporterSecret : Bytes
  /-- The sequence number. -/
  seqNum : UInt64
  deriving DecidableEq, Repr

/-- `keySchedule`: no `VerifyPSKInputs` here; an absent `pskInputs` means the default
(empty) PSK and id, and `pskInputs.mode` is not read. -/
def keySchedule (p : KeyScheduleParams) : Outcome Context := do
  let psk := (p.pskInputs.map (·.psk)).getD []
  let pskId := (p.pskInputs.map (·.id)).getD []
  let pskIdHash ← p.hkdf.labeledExtract [] (utf8 "psk_id_hash") pskId p.suiteId
  let infoHash ← p.hkdf.labeledExtract [] (utf8 "info_hash") p.info p.suiteId
  let ctx := [p.mode.byte] ++ pskIdHash ++ infoHash
  let secret ← p.hkdf.labeledExtract p.sharedSecret (utf8 "secret") psk p.suiteId
  let key ← p.hkdf.labeledExpand secret (utf8 "key") ctx p.keyLength p.suiteId
  let nonce ← p.hkdf.labeledExpand secret (utf8 "base_nonce") ctx p.ivLength p.suiteId
  let exporterSecret ← p.hkdf.labeledExpand secret (utf8 "exp") ctx p.hkdf.hash.L p.suiteId
  pure ⟨key, nonce, exporterSecret, p.seqNum⟩

/-- `setupWithDecap` for a static key `skR`: `authDecap` in the two auth modes, `decap`
otherwise, then `keySchedule` with the mode given to setup. -/
def setupWithDecap (mode : Mode) (d : DHKEM Sk Pk) (skR : Sk) (enc : Bytes) (pkE : Pk)
    (pkS : Option Pk) (info : Bytes) (pskInputs : Option PskInputs) (suiteId : Bytes)
    (keyLength ivLength : Nat) (hkdf : Hkdf) (seqNum : UInt64) : Outcome Context := do
  let ss ← match mode, pkS with
    | .auth, some s | .authPsk, some s => d.authDecap skR enc pkE s
    | .auth, none | .authPsk, none => .error (.exception "folly::OptionalEmptyException")
    | .base, _ | .psk, _ => d.decap skR enc pkE
  keySchedule ⟨mode, ss, info, pskInputs, hkdf, suiteId, keyLength, ivLength, seqNum⟩

/-! ## Context (`Context.cpp`, `CryptoUtil.h`) -/

/-! `createIV`, the IV prefix then the last 8 octets XORed with `seqNum` big-endian, is
`RFC9001QuicTlsRecovery`'s model of it, re-exported here; `Relation.Fizz.Hpke.createIV_eq_xorBytes`
restates it with `be` and `xorBytes`. -/

export Quic9002.Mvfst (createIV)

/-- `HpkeContextImpl::incrementSeq`: refuses once `seqNum_ >= UINT64_MAX - 1`. -/
def incrementSeq (seq : UInt64) : Outcome UInt64 :=
  if 2 ^ 64 - 2 ≤ seq.toNat then .error (.error "MessageLimitReachedError: When incrementing seqNum")
  else .ok (seq + 1)

/-- `HpkeContextImpl::seal` for a sender context: `cipher_->encrypt` writes the ciphertext under
`createIV(seqNum_)` into `ret` first, then `incrementSeq` runs. The nonce is used either way; the
result pairs it with the increment's outcome. When `incrementSeq` refuses, `seal` fails with
`seqNum_` unchanged (`seal_refused_keeps_seq`), as in RFC 9180's pseudocode (Seal, then
IncrementSeq). -/
def sealOnce (iv : Bytes) (seq : UInt64) : Bytes × Outcome UInt64 :=
  (createIV seq iv, incrementSeq seq)

/-- `n` consecutive `seal`s that all succeed: the nonces used, in order (an error if one is
refused). -/
def sealNonces (iv : Bytes) : Nat → UInt64 → Outcome (List Bytes)
  | 0, _ => .ok []
  | n + 1, seq => do
    let seq' ← (sealOnce iv seq).2
    let rest ← sealNonces iv n seq'
    pure ((sealOnce iv seq).1 :: rest)

/-- `HpkeContextImpl::exportSecret`: the `255 * hashLength` bound, then `labeledExpand("sec")`. -/
def exportSecret (hkdf : Hkdf) (exporterSecret exporterContext : Bytes) (desiredLength : Nat)
    (suiteId : Bytes) : Outcome Bytes :=
  if 255 * hkdf.hash.L < desiredLength then
    .error (.error "desired length for exported secret exceeds maximum")
  else hkdf.labeledExpand exporterSecret (utf8 "sec") exporterContext desiredLength suiteId

/-! ## Production DHKEM wiring -/

/-- Fizz ECH (`constructHpkeSetupResult`, `setupDecryptionContext`) constructs the `DHKEM`'s
`hpke::Hkdf` from the cipher suite's `kdf_id`, not from the KEM. -/
def callerDhkemHash (F : HashFamily) (_kem : KemId) (suiteKdf : KdfId) : HashFn :=
  suiteKdf.hash F

/-- Fizz's own HPKE test (`HpkeTest.cpp`) uses `getHashFunctionForKEM(kemId)` instead. -/
def getHashFunctionForKEM : KemId → Outcome KdfId
  | .p256 => .ok .sha256
  | .p384 => .ok .sha384
  | .p521 => .ok .sha512
  | .x25519 => .ok .sha256
  | .x448 => .error (.error "can't make KEM hash function: not implemented")

end Hkdf.Model.Fizz.Hpke
