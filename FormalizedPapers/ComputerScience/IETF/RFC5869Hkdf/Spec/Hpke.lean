/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hkdf

/-!
# RFC 9180 HPKE: KDF layering, DHKEM, key schedule and context

The KEM, KDF and AEAD are parameters: hashes are opaque (`HashFamily`), Diffie-Hellman is an
abstract `DhGroup`, and the AEAD appears only through the nonce each Seal uses. Section
numbers are RFC 9180's. Verified errata 7934 and 7937 change wording only (`info` parameter,
the DeriveKeyPair `suite_id`); nothing here depends on them.
-/

namespace Hkdf.Spec.Hpke

/-- `"HPKE-v1"` (§4). -/
def versionLabel : Bytes := utf8 "HPKE-v1"

/-- Errors of the functions below (§8.2 lists the RFC's error names). -/
inductive Error where
  | i2osp
  | expand
  | inconsistentPsk
  | pskNotNeeded
  | missingPsk
  | messageLimitReached
  deriving DecidableEq, Repr

/-- §4 `LabeledExtract(salt, label, ikm)` with the implicit `suite_id`. -/
def labeledExtract (h : HashFn) (suiteId salt label ikm : Bytes) : Bytes :=
  extract h (some salt) (versionLabel ++ suiteId ++ label ++ ikm)

/-- §4 `labeled_info = concat(I2OSP(L, 2), "HPKE-v1", suite_id, label, info)`. -/
def labeledInfo (suiteId label info : Bytes) (L : Nat) : Bytes :=
  be L 2 ++ versionLabel ++ suiteId ++ label ++ info

/-- §4 `LabeledExpand(prk, label, info, L)`; I2OSP fails for `L ≥ 2^16`. -/
def labeledExpand (h : HashFn) (suiteId prk label info : Bytes) (L : Nat) : Except Error Bytes :=
  match i2osp L 2 with
  | none => .error .i2osp
  | some _ =>
    match expand h prk (labeledInfo suiteId label info L) L with
    | .ok okm => .ok okm
    | .error _ => .error .expand

/-! ## Algorithm identifiers (§7) -/

/-- Table 2 KEMs. -/
inductive KemId where
  | p256 | p384 | p521 | x25519 | x448
  deriving DecidableEq, Repr

/-- Table 3 KDFs. -/
inductive KdfId where
  | sha256 | sha384 | sha512
  deriving DecidableEq, Repr

/-- Table 5 AEADs. -/
inductive AeadId where
  | aes128gcm | aes256gcm | chacha20poly1305 | exportOnly
  deriving DecidableEq, Repr

/-- Table 2 KEM identifiers. -/
def KemId.code : KemId → Nat
  | .p256 => 0x0010 | .p384 => 0x0011 | .p521 => 0x0012 | .x25519 => 0x0020 | .x448 => 0x0021

/-- Table 3 KDF identifiers. -/
def KdfId.code : KdfId → Nat
  | .sha256 => 0x0001 | .sha384 => 0x0002 | .sha512 => 0x0003

/-- Table 5 AEAD identifiers. -/
def AeadId.code : AeadId → Nat
  | .aes128gcm => 0x0001 | .aes256gcm => 0x0002 | .chacha20poly1305 => 0x0003
  | .exportOnly => 0xFFFF

/-- Table 2: the KDF inside each DHKEM, `DHKEM(Group, KDF)`. -/
def KemId.kdf : KemId → KdfId
  | .p256 => .sha256 | .p384 => .sha384 | .p521 => .sha512 | .x25519 => .sha256 | .x448 => .sha512

/-- Table 2 `Nsecret`. -/
def KemId.nsecret : KemId → Nat
  | .p256 => 32 | .p384 => 48 | .p521 => 64 | .x25519 => 32 | .x448 => 64

/-- The hash behind a KDF. -/
def KdfId.hash (F : HashFamily) : KdfId → HashFn
  | .sha256 => F.sha256 | .sha384 => F.sha384 | .sha512 => F.sha512

/-- Table 5 `Nk` (0 for export-only, which computes no key). -/
def AeadId.nk : AeadId → Nat
  | .aes128gcm => 16 | .aes256gcm => 32 | .chacha20poly1305 => 32 | .exportOnly => 0

/-- Table 5 `Nn` (0 for export-only). -/
def AeadId.nn : AeadId → Nat
  | .aes128gcm => 12 | .aes256gcm => 12 | .chacha20poly1305 => 12 | .exportOnly => 0

/-- §4.1 `suite_id = concat("KEM", I2OSP(kem_id, 2))`. -/
def kemSuiteId (kem : KemId) : Bytes := utf8 "KEM" ++ be kem.code 2

/-- A ciphersuite (§4). -/
structure Suite where
  /-- The KEM. -/
  kem : KemId
  /-- The KDF. -/
  kdf : KdfId
  /-- The AEAD. -/
  aead : AeadId
  deriving DecidableEq, Repr

/-- §5.1 `suite_id = concat("HPKE", I2OSP(kem_id, 2), I2OSP(kdf_id, 2), I2OSP(aead_id, 2))`. -/
def Suite.id (s : Suite) : Bytes :=
  utf8 "HPKE" ++ be s.kem.code 2 ++ be s.kdf.code 2 ++ be s.aead.code 2

/-! ## DHKEM (§4.1) -/

/-- A Diffie-Hellman group, uninterpreted: `dh`, `pk(sk)` and `SerializePublicKey`.
Deserialization, validation (§7.1.4) and `ValidationError` are outside this model. -/
structure DhGroup (Sk Pk : Type) where
  /-- `DH(skX, pkY)`. -/
  dh : Sk → Pk → Bytes
  /-- `pk(skX)`. -/
  pk : Sk → Pk
  /-- `SerializePublicKey`. -/
  serialize : Pk → Bytes

/-- §4.1 `ExtractAndExpand(dh, kem_context)`, using the DHKEM's own KDF (Table 2), not the
ciphersuite's KDF: "Implementations MUST make sure to use the constants (Nh) and function
calls (LabeledExtract and LabeledExpand) of the appropriate KDF when implementing DHKEM." -/
def extractAndExpand (F : HashFamily) (kem : KemId) (dh kemContext : Bytes) : Except Error Bytes :=
  let h := kem.kdf.hash F
  let eaePrk := labeledExtract h (kemSuiteId kem) [] (utf8 "eae_prk") dh
  labeledExpand h (kemSuiteId kem) eaePrk (utf8 "shared_secret") kemContext kem.nsecret

variable {Sk Pk : Type}

/-- §4.1 `Encap(pkR)` with the ephemeral key `skE` as input; returns `(shared_secret, enc)`. -/
def encap (F : HashFamily) (kem : KemId) (G : DhGroup Sk Pk) (skE : Sk) (pkR : Pk) :
    Except Error (Bytes × Bytes) := do
  let enc := G.serialize (G.pk skE)
  let ss ← extractAndExpand F kem (G.dh skE pkR) (enc ++ G.serialize pkR)
  pure (ss, enc)

/-- §4.1 `Decap(enc, skR)`; `pkE` is `DeserializePublicKey(enc)`. -/
def decap (F : HashFamily) (kem : KemId) (G : DhGroup Sk Pk) (enc : Bytes) (pkE : Pk) (skR : Sk) :
    Except Error Bytes :=
  extractAndExpand F kem (G.dh skR pkE) (enc ++ G.serialize (G.pk skR))

/-- §4.1 `AuthEncap(pkR, skS)`. -/
def authEncap (F : HashFamily) (kem : KemId) (G : DhGroup Sk Pk) (skE : Sk) (pkR : Pk) (skS : Sk) :
    Except Error (Bytes × Bytes) := do
  let enc := G.serialize (G.pk skE)
  let ss ← extractAndExpand F kem (G.dh skE pkR ++ G.dh skS pkR)
    (enc ++ G.serialize pkR ++ G.serialize (G.pk skS))
  pure (ss, enc)

/-- §4.1 `AuthDecap(enc, skR, pkS)`. -/
def authDecap (F : HashFamily) (kem : KemId) (G : DhGroup Sk Pk) (enc : Bytes) (pkE : Pk) (skR : Sk)
    (pkS : Pk) : Except Error Bytes :=
  extractAndExpand F kem (G.dh skR pkE ++ G.dh skR pkS)
    (enc ++ G.serialize (G.pk skR) ++ G.serialize pkS)

/-! ## Key schedule (§5.1) -/

/-- Table 1 modes. -/
inductive Mode where
  | base | psk | auth | authPsk
  deriving DecidableEq, Repr

/-- Table 1 mode values. -/
def Mode.byte : Mode → UInt8
  | .base => 0x00 | .psk => 0x01 | .auth => 0x02 | .authPsk => 0x03

/-- §5.1 `VerifyPSKInputs`; the defaults are the empty string. -/
def verifyPskInputs (mode : Mode) (psk pskId : Bytes) : Except Error Unit :=
  let gotPsk := !psk.isEmpty
  let gotPskId := !pskId.isEmpty
  if gotPsk != gotPskId then .error .inconsistentPsk
  else if gotPsk && (mode == .base || mode == .auth) then .error .pskNotNeeded
  else if !gotPsk && (mode == .psk || mode == .authPsk) then .error .missingPsk
  else .ok ()

/-- §5.2 context state: key, base nonce, sequence number, exporter secret. -/
structure Context where
  /-- The AEAD key. -/
  key : Bytes
  /-- The base nonce. -/
  baseNonce : Bytes
  /-- The sequence number. -/
  seq : Nat
  /-- The exporter secret. -/
  exporterSecret : Bytes
  deriving DecidableEq, Repr

/-- §5.1 `KeySchedule<ROLE>(mode, shared_secret, info, psk, psk_id)`. -/
def keySchedule (F : HashFamily) (s : Suite) (mode : Mode) (sharedSecret info psk pskId : Bytes) :
    Except Error Context := do
  verifyPskInputs mode psk pskId
  let h := s.kdf.hash F
  let pskIdHash := labeledExtract h s.id [] (utf8 "psk_id_hash") pskId
  let infoHash := labeledExtract h s.id [] (utf8 "info_hash") info
  let ctx := [mode.byte] ++ pskIdHash ++ infoHash
  let secret := labeledExtract h s.id sharedSecret (utf8 "secret") psk
  let key ← labeledExpand h s.id secret (utf8 "key") ctx s.aead.nk
  let baseNonce ← labeledExpand h s.id secret (utf8 "base_nonce") ctx s.aead.nn
  let exporterSecret ← labeledExpand h s.id secret (utf8 "exp") ctx h.L
  pure ⟨key, baseNonce, 0, exporterSecret⟩

/-! ## Encryption context (§5.2, §5.3) -/

/-- §5.2 `ComputeNonce(seq) = xor(base_nonce, I2OSP(seq, Nn))`. `be` reduces `seq` modulo
`256^Nn` where `I2OSP` would fail; `incrementSeq` keeps `seq < 2^(8 Nn)`, so that never happens
on a context it produced. -/
def computeNonce (c : Context) (nn : Nat) : Bytes := xorBytes c.baseNonce (be c.seq nn)

/-- §5.2 `IncrementSeq`: `MessageLimitReachedError` once `seq ≥ 2^(8*Nn) - 1`, never a wrap. -/
def incrementSeq (nn : Nat) (c : Context) : Except Error Context :=
  if 2 ^ (8 * nn) - 1 ≤ c.seq then .error .messageLimitReached else .ok { c with seq := c.seq + 1 }

/-- §5.2 `ContextS.Seal` at the nonce level: the nonce it uses and the next context (the
AEAD is opaque, so the ciphertext is not modeled). RFC 9180 seals before `IncrementSeq`; when
`IncrementSeq` raises, Seal raises and returns no ciphertext, which is `.error` here. -/
def sealNonce (nn : Nat) (c : Context) : Except Error (Bytes × Context) := do
  let c' ← incrementSeq nn c
  pure (computeNonce c nn, c')

/-- `n` consecutive Seals: the nonces used, in order. -/
def sealNonces (nn : Nat) : Nat → Context → Except Error (List Bytes)
  | 0, _ => .ok []
  | n + 1, c => do
    let (nonce, c') ← sealNonce nn c
    let rest ← sealNonces nn n c'
    pure (nonce :: rest)

/-- §5.3 `Context.Export(exporter_context, L)`. -/
def exportSecret (F : HashFamily) (s : Suite) (c : Context) (exporterContext : Bytes) (L : Nat) :
    Except Error Bytes :=
  labeledExpand (s.kdf.hash F) s.id c.exporterSecret (utf8 "sec") exporterContext L

/-! ## Characterizations -/

theorem i2osp_two {L : Nat} (hL : L < 65536) : i2osp L 2 = some (be L 2) := by
  have : L < 256 ^ 2 := by rw [show (256 : Nat) ^ 2 = 65536 from rfl]; exact hL
  simp [i2osp, this]

/-- On its domain `LabeledExpand` is Expand over `labeled_info`. -/
theorem labeledExpand_eq_value {h : HashFn} {L : Nat} (hL : L ≤ 255 * h.L) (h16 : L < 65536)
    (suiteId prk label info : Bytes) :
    labeledExpand h suiteId prk label info L =
      .ok (expandValue h prk (labeledInfo suiteId label info L) L) := by
  simp [labeledExpand, i2osp_two h16, expand_eq_value hL]

/-- §5.1: `VerifyPSKInputs` succeeds exactly when `psk` and `psk_id` are both present or both
absent, and present exactly in the PSK modes. -/
theorem verifyPskInputs_ok_iff (mode : Mode) (psk pskId : Bytes) :
    verifyPskInputs mode psk pskId = .ok () ↔
      (psk = [] ↔ pskId = []) ∧ (psk ≠ [] ↔ (mode = .psk ∨ mode = .authPsk)) := by
  cases mode <;> cases psk <;> cases pskId <;> simp [verifyPskInputs]

/-- Distinct sequence numbers below `2^(8*Nn)` give distinct nonces. -/
theorem computeNonce_inj {c₁ c₂ : Context} {nn : Nat} (hb : c₁.baseNonce = c₂.baseNonce)
    (hlen : c₁.baseNonce.length = nn) (h1 : c₁.seq < 2 ^ (8 * nn)) (h2 : c₂.seq < 2 ^ (8 * nn))
    (h : computeNonce c₁ nn = computeNonce c₂ nn) : c₁.seq = c₂.seq := by
  have hp : (256 : Nat) ^ nn = 2 ^ (8 * nn) := by rw [Nat.pow_mul]
  unfold computeNonce at h
  rw [hb] at h hlen
  have := xorBytes_inj_right (by simp; omega) (by simp; omega) (by simp) h
  exact be_inj (by rw [hp]; exact h1) (by rw [hp]; exact h2) this

end Hkdf.Spec.Hpke
