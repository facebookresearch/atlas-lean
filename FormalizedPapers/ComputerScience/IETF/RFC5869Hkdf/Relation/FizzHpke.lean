/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Model.FizzHpke
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Relation.FizzHkdf
import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Spec.Record

/-!
# Fizz HPKE against RFC 9180

Conformance: labeled KDF calls, suite ids, the key schedule when `VerifyPSKInputs` holds,
nonces, export, and DHKEM when it is built with the KEM's own KDF. Divergences: the key
schedule skips `VerifyPSKInputs` for the mode it runs; the sequence limit is stricter than
the RFC's (permitted); and the production callers build the DHKEM with the suite's KDF.
-/

namespace Hkdf.Relation.Fizz.Hpke

open Hkdf.Model.Fizz Hkdf.Model.Fizz.Hpke
open Hkdf.Spec.Hpke (Mode KemId KdfId AeadId Suite DhGroup verifyPskInputs labeledInfo kemSuiteId
  versionLabel i2osp_two)

variable {F : HashFamily} {Sk Pk : Type}

/-- The hash behind any RFC 9180 KDF is well formed, with `B ≤ 128` and `32 ≤ L ≤ 64`. -/
theorem kdf_facts (hF : F.WF) (k : KdfId) :
    (k.hash F).WF ∧ (k.hash F).B ≤ kHashMaxBlockSize ∧ 32 ≤ (k.hash F).L ∧ (k.hash F).L ≤ 64 := by
  have := hF.len256; have := hF.len384; have := hF.len512
  have := hF.blk256; have := hF.blk384; have := hF.blk512
  cases k <;> simp only [KdfId.hash, kHashMaxBlockSize]
  · exact ⟨hF.sha256, by omega, by omega, by omega⟩
  · exact ⟨hF.sha384, by omega, by omega, by omega⟩
  · exact ⟨hF.sha512, by omega, by omega, by omega⟩

/-- Table 2 is consistent: `Nsecret` is the output length of the KEM's own KDF. -/
theorem nsecret_eq (hF : F.WF) (kem : KemId) : kem.nsecret = (kem.kdf.hash F).L := by
  cases kem <;> simp [KemId.nsecret, KemId.kdf, KdfId.hash, hF.len256, hF.len384, hF.len512]

theorem v1_hash (h : HashFn) : (Hkdf.v1 h).hash = h := rfl

theorem generateHpkeSuiteId_eq (s : Suite) : generateHpkeSuiteId s.kem s.kdf s.aead = s.id := rfl

theorem generateKemSuiteId_eq {kem : KemId} (hk : kem ≠ .x448) :
    generateKemSuiteId kem = .ok (kemSuiteId kem) := by
  cases kem <;> first | exact absurd rfl hk | rfl

/-- `Hkdf::labeledExtract` (v1) is RFC 9180 `LabeledExtract`. -/
theorem labeledExtract_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize)
    (suiteId salt label ikm : Bytes) :
    (Hkdf.v1 h).labeledExtract salt label ikm suiteId =
      .ok (Spec.Hpke.labeledExtract h suiteId salt label ikm) := by
  simp only [Hkdf.labeledExtract, Hkdf.v1, Relation.Fizz.extract_eq hw hB]
  rfl

/-- `Hkdf::labeledExpand` (v1) on its domain is RFC 9180 `LabeledExpand`. -/
theorem labeledExpand_eq_value {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize)
    {prk : Bytes} (hp : prk.length = h.L) {L : Nat} (hL : L ≤ 255 * h.L) (h16 : L < 65536)
    (suiteId label info : Bytes) :
    (Hkdf.v1 h).labeledExpand prk label info L suiteId =
      .ok (Spec.expandValue h prk (labeledInfo suiteId label info L) L) := by
  have h16' : ¬ 65535 < L := by omega
  simp only [Hkdf.labeledExpand, h16', ↓reduceIte, Hkdf.v1, Relation.Fizz.expand_eq hw hB hp,
    Spec.expand_eq_value hL]
  rfl

/-- `Hkdf::labeledExpand` (v1) and RFC 9180 `LabeledExpand` succeed together and agree. -/
theorem labeledExpand_toOption {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize)
    (h64 : h.L ≤ 64) {prk : Bytes} (hp : prk.length = h.L) (suiteId label info : Bytes) (L : Nat) :
    ((Hkdf.v1 h).labeledExpand prk label info L suiteId).toOption =
      (Spec.Hpke.labeledExpand h suiteId prk label info L).toOption := by
  by_cases hL : L ≤ 255 * h.L
  · rw [labeledExpand_eq_value hw hB hp hL (by omega), Spec.Hpke.labeledExpand_eq_value hL (by omega)]
    rfl
  · by_cases h16 : 65535 < L
    · have : ¬ L < 256 ^ 2 := by rw [show (256 : Nat) ^ 2 = 65536 from rfl]; omega
      simp [Hkdf.labeledExpand, h16, Spec.Hpke.labeledExpand, i2osp, this, Except.toOption]
    · have hl : 255 * h.L < L := by omega
      simp [Hkdf.labeledExpand, h16, Hkdf.v1, Relation.Fizz.expand_eq hw hB hp,
        Spec.Hpke.labeledExpand, i2osp_two (show L < 65536 by omega), Spec.expand, hl,
        Except.mapError, Except.toOption]

/-- The values a successful key schedule computes, shared by Fizz and RFC 9180. -/
def ksValue (h : HashFn) (mode : Mode) (ss info psk pskId suiteId : Bytes) (nk nn : Nat)
    (seq : UInt64) : Model.Fizz.Hpke.Context :=
  let ctx := [mode.byte] ++ Spec.Hpke.labeledExtract h suiteId [] (utf8 "psk_id_hash") pskId ++
    Spec.Hpke.labeledExtract h suiteId [] (utf8 "info_hash") info
  let secret := Spec.Hpke.labeledExtract h suiteId ss (utf8 "secret") psk
  ⟨Spec.expandValue h secret (labeledInfo suiteId (utf8 "key") ctx nk) nk,
    Spec.expandValue h secret (labeledInfo suiteId (utf8 "base_nonce") ctx nn) nn,
    Spec.expandValue h secret (labeledInfo suiteId (utf8 "exp") ctx h.L) h.L, seq⟩

/-- Fizz's key derivation always succeeds (for in-range key and IV lengths; `setKey` is assumed
to succeed), whatever the mode
and PSK inputs. -/
theorem keySchedule_value {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (h64 : h.L ≤ 64)
    (p : KeyScheduleParams) (hk : p.hkdf = Hkdf.v1 h) (hnk : p.keyLength ≤ 255 * h.L)
    (hnn : p.ivLength ≤ 255 * h.L) :
    Model.Fizz.Hpke.keySchedule p = .ok (ksValue h p.mode p.sharedSecret p.info ((p.pskInputs.map (·.psk)).getD [])
      ((p.pskInputs.map (·.id)).getD []) p.suiteId p.keyLength p.ivLength p.seqNum) := by
  have hs : ∀ salt label ikm, (Spec.Hpke.labeledExtract h p.suiteId salt label ikm).length = h.L :=
    fun _ _ _ => Spec.length_extract hw _ _
  have hL : h.L ≤ 255 * h.L := by omega
  simp only [Model.Fizz.Hpke.keySchedule, hk, v1_hash, labeledExtract_eq hw hB, bind, Except.bind,
    labeledExpand_eq_value hw hB (hs _ _ _) hnk (by omega),
    labeledExpand_eq_value hw hB (hs _ _ _) hnn (by omega),
    labeledExpand_eq_value hw hB (hs _ _ _) hL (by omega)]
  rfl

/-- Projection of Fizz's context onto RFC 9180's (sequence number as a natural number). -/
def Context.toSpec (c : Model.Fizz.Hpke.Context) : Spec.Hpke.Context :=
  ⟨c.key, c.iv, c.seqNum.toNat, c.exporterSecret⟩

/-- Conformance: when `VerifyPSKInputs` holds for the mode Fizz runs and the PSK it uses,
Fizz's key schedule is RFC 9180's (initial sequence number 0). -/
theorem keySchedule_eq (hF : F.WF) (s : Suite) (mode : Mode) (ss info : Bytes)
    (pi : Option PskInputs)
    (hv : verifyPskInputs mode ((pi.map (·.psk)).getD []) ((pi.map (·.id)).getD []) = .ok ()) :
    ∃ c, Model.Fizz.Hpke.keySchedule
        ⟨mode, ss, info, pi, Hkdf.v1 (s.kdf.hash F), s.id, s.aead.nk, s.aead.nn, 0⟩ = .ok c ∧
      Spec.Hpke.keySchedule F s mode ss info ((pi.map (·.psk)).getD []) ((pi.map (·.id)).getD []) =
        .ok (Context.toSpec c) := by
  obtain ⟨hw, hB, h32, h64⟩ := kdf_facts hF s.kdf
  have hnk : s.aead.nk ≤ 255 * (s.kdf.hash F).L := by cases s.aead <;> simp [AeadId.nk] <;> omega
  have hnn : s.aead.nn ≤ 255 * (s.kdf.hash F).L := by cases s.aead <;> simp [AeadId.nn] <;> omega
  refine ⟨_, keySchedule_value hw hB h64 _ rfl hnk hnn, ?_⟩
  have hL : (s.kdf.hash F).L ≤ 255 * (s.kdf.hash F).L := by omega
  simp only [Spec.Hpke.keySchedule, hv, bind, Except.bind,
    Spec.Hpke.labeledExpand_eq_value hnk (by omega), Spec.Hpke.labeledExpand_eq_value hnn (by omega),
    Spec.Hpke.labeledExpand_eq_value hL (by omega)]
  rfl

/-- Divergence (bug candidate): `setupWithDecap(Mode::Psk, ..., folly::none, ...)`, given any
successful decapsulation `ss` (`decap_eq` gives RFC 9180's), runs the PSK-mode key schedule
with the empty PSK; RFC 9180 §5.1 raises "Missing required PSK input". `setupWithEncap` passes
`pskInputs` to `keySchedule` the same way (`Hpke.cpp:120-155`). -/
theorem psk_mode_without_psk (hF : F.WF) (s : Suite) (d : DHKEM Sk Pk) {skR : Sk}
    {enc : Bytes} {pkE : Pk} (pkS : Option Pk) {ss : Bytes} (hdecap : d.decap skR enc pkE = .ok ss)
    (info : Bytes) :
    (∃ c, setupWithDecap .psk d skR enc pkE pkS info none s.id s.aead.nk s.aead.nn
        (Hkdf.v1 (s.kdf.hash F)) 0 = .ok c) ∧
      Spec.Hpke.keySchedule F s .psk ss info [] [] = .error .missingPsk := by
  obtain ⟨hw, hB, h32, h64⟩ := kdf_facts hF s.kdf
  have hnk : s.aead.nk ≤ 255 * (s.kdf.hash F).L := by cases s.aead <;> simp [AeadId.nk] <;> omega
  have hnn : s.aead.nn ≤ 255 * (s.kdf.hash F).L := by cases s.aead <;> simp [AeadId.nn] <;> omega
  have hks := keySchedule_value hw hB h64
    ⟨.psk, ss, info, none, Hkdf.v1 (s.kdf.hash F), s.id, s.aead.nk, s.aead.nn, 0⟩ rfl hnk hnn
  refine ⟨?_, rfl⟩
  cases pkS <;> exact ⟨_, (by simp only [setupWithDecap, hdecap, bind, Except.bind]; exact hks)⟩

/-- Divergence (bug candidate): `PskInputs` validated for `Mode::Psk` and passed to a
`Mode::Base` `setupWithDecap` run the base-mode key schedule with that PSK; RFC 9180 §5.1
raises "PSK input provided when not needed". -/
theorem mode_mismatch_accepted (hF : F.WF) (s : Suite) (d : DHKEM Sk Pk) {skR : Sk}
    {enc : Bytes} {pkE : Pk} (pkS : Option Pk) {ss : Bytes} (hdecap : d.decap skR enc pkE = .ok ss)
    (info : Bytes) {psk id : Bytes} (hpsk : psk ≠ []) (hid : id ≠ []) :
    ∃ p, PskInputs.create .psk psk id = .ok p ∧
      (∃ c, setupWithDecap .base d skR enc pkE pkS info (some p) s.id s.aead.nk s.aead.nn
        (Hkdf.v1 (s.kdf.hash F)) 0 = .ok c) ∧
      Spec.Hpke.keySchedule F s .base ss info psk id = .error .pskNotNeeded := by
  obtain ⟨hw, hB, h32, h64⟩ := kdf_facts hF s.kdf
  have hnk : s.aead.nk ≤ 255 * (s.kdf.hash F).L := by cases s.aead <;> simp [AeadId.nk] <;> omega
  have hnn : s.aead.nn ≤ 255 * (s.kdf.hash F).L := by cases s.aead <;> simp [AeadId.nn] <;> omega
  have hp' : psk.isEmpty = false := by cases psk <;> simp_all
  have hi' : id.isEmpty = false := by cases id <;> simp_all
  have hks := keySchedule_value hw hB h64
    ⟨.base, ss, info, some ⟨.psk, psk, id⟩, Hkdf.v1 (s.kdf.hash F), s.id, s.aead.nk, s.aead.nn, 0⟩
    rfl hnk hnn
  refine ⟨⟨.psk, psk, id⟩, by simp [PskInputs.create, hp', hi'], ?_, ?_⟩
  · cases pkS <;> exact ⟨_, (by simp only [setupWithDecap, hdecap, bind, Except.bind]; exact hks)⟩
  · simp [Spec.Hpke.keySchedule, verifyPskInputs, hp', hi', bind, Except.bind]

/-! ## Nonces and sequence numbers

`createIV` is `RFC9001QuicTlsRecovery`'s `Quic9002.Mvfst.createIV`. The bridge lemmas below
restate it with this package's `be` and `xorBytes` (`createIV_eq_xorBytes`) and identify it with
`RFC9846Tls13`'s TLS 1.3 per-record nonce (`createIV_eq_nonce`), whose injectivity
(`Tls13.Spec.nonce_injective`) gives `createIV_inj`. -/

private theorem toUInt8_shiftRight (x s : UInt64) (k : Nat) (hs : s.toNat = k) (hk : k < 64) :
    (x >>> s).toUInt8 = UInt8.ofNat (x.toNat / 2 ^ k) := by
  apply UInt8.toNat.inj
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

/-- `RFC9001QuicTlsRecovery`'s `be64` is `be · 8` of the value. -/
theorem be64_eq_be (x : UInt64) : Quic9002.Mvfst.be64 x = be x.toNat 8 := by
  have e : x.toUInt8 = UInt8.ofNat x.toNat := by
    apply UInt8.toNat.inj; rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']
  simp only [Quic9002.Mvfst.be64, be, List.nil_append, List.cons_append,
    toUInt8_shiftRight x 56 56 rfl (by decide), toUInt8_shiftRight x 48 48 rfl (by decide),
    toUInt8_shiftRight x 40 40 rfl (by decide), toUInt8_shiftRight x 32 32 rfl (by decide),
    toUInt8_shiftRight x 24 24 rfl (by decide), toUInt8_shiftRight x 16 16 rfl (by decide),
    toUInt8_shiftRight x 8 8 rfl (by decide), e, Nat.div_div_eq_div_mul]

/-- `RFC9846Tls13`'s `be64` is `be · 8` of the value. -/
theorem tls_be64_eq_be (x : UInt64) : Tls13.Spec.be64 x = be x.toNat 8 := by
  have e : ∀ a : Nat, (a % 256).toUInt8 = UInt8.ofNat a := fun a => by
    apply UInt8.toNat.inj
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  simp only [Tls13.Spec.be64, List.map_cons, List.map_nil, be, List.nil_append, List.cons_append, e,
    Nat.div_div_eq_div_mul, Nat.pow_zero, Nat.div_one]

/-- `xorPrefix n` on at most `n` octets, with a mask at least as long, XORs every octet. -/
theorem xorPrefix_eq_zipWith : ∀ (n : Nat) (bytes mask : Bytes), bytes.length ≤ n →
    bytes.length ≤ mask.length → Quic9002.xorPrefix n bytes mask = List.zipWith (· ^^^ ·) bytes mask
  | 0, [], _, _, _ => by simp [Quic9002.xorPrefix]
  | 0, _ :: _, _, h, _ => absurd h (by simp)
  | n + 1, [], mask, _, _ => by simp [Quic9002.xorPrefix]
  | n + 1, _ :: _, [], _, h => absurd h (by simp)
  | n + 1, b :: bs, m :: ms, h1, h2 => by
    simp only [Quic9002.xorPrefix, List.zipWith_cons_cons, List.cons.injEq, true_and]
    exact xorPrefix_eq_zipWith n bs ms (by simp at h1; omega) (by simp at h2; omega)

/-- `createIV` with this package's octet helpers: the IV prefix, then `xorBytes` of the
big-endian sequence number with the last 8 octets. -/
theorem createIV_eq_xorBytes (seq : UInt64) (iv : Bytes) :
    createIV seq iv = iv.take (iv.length - 8) ++ xorBytes (be seq.toNat 8) (iv.drop (iv.length - 8)) := by
  have h := xorPrefix_eq_zipWith 8 (iv.drop (iv.length - 8)) (Quic9002.Mvfst.be64 seq)
    (by simp; omega) (by simp [Quic9002.Mvfst.be64]; omega)
  simp only [Quic9002.Mvfst.createIV]
  rw [h, be64_eq_be, xorBytes, Relation.Fizz.zipWith_xor_comm (iv.drop _)]

/-- For an IV of at least 8 octets, Fizz's `createIV` is RFC 9846 §5.3's per-record nonce
(`Tls13.Spec.nonce`, `RFC9846Tls13`): the sequence number left-padded with zeros to the IV's
length and XORed with it. -/
theorem createIV_eq_nonce {iv : Bytes} (hl : 8 ≤ iv.length) (seq : UInt64) :
    createIV seq iv = Tls13.Spec.nonce iv seq := by
  have ht : (iv.take (iv.length - 8)).length = iv.length - 8 := by
    simp only [List.length_take]; omega
  have hz : List.zipWith (· ^^^ ·) (List.replicate (iv.length - 8) (0 : UInt8)) (iv.take (iv.length - 8)) =
      iv.take (iv.length - 8) := by
    have := xorBytes_zeros_right (iv.take (iv.length - 8))
    rw [ht] at this
    rw [Relation.Fizz.zipWith_xor_comm]; exact this
  have hn : Tls13.Spec.nonce iv seq = List.zipWith (· ^^^ ·)
      (List.replicate (iv.length - 8) 0 ++ be seq.toNat 8) (iv.take (iv.length - 8) ++ iv.drop (iv.length - 8)) := by
    rw [List.take_append_drop, Tls13.Spec.nonce, tls_be64_eq_be]
  rw [createIV_eq_xorBytes, hn, List.zipWith_append (by rw [ht]; simp), hz, xorBytes]

theorem createIV_eq_computeNonce {iv : Bytes} {nn : Nat} (hl : iv.length = nn) (h8 : 8 ≤ nn)
    (seq : UInt64) (key es : Bytes) :
    createIV seq iv = Spec.Hpke.computeNonce ⟨key, iv, seq.toNat, es⟩ nn := by
  have hlt : seq.toNat < 256 ^ 8 := by
    have := seq.toNat_lt; rwa [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl] at this
  have hbe : be seq.toNat nn = zeros (nn - 8) ++ be seq.toNat 8 := by
    rw [← be_add_of_lt (nn - 8) hlt]; congr 1; omega
  simp only [createIV_eq_xorBytes, Spec.Hpke.computeNonce, hbe, hl]
  have ht : (iv.take (nn - 8)).length = nn - 8 := by simp; omega
  have hsplit := (List.take_append_drop (nn - 8) iv).symm
  conv => rhs; rw [hsplit]
  simp only [xorBytes]
  rw [List.zipWith_append (by rw [ht]; simp [zeros])]
  have hz : List.zipWith (· ^^^ ·) (iv.take (nn - 8)) (zeros (nn - 8)) = iv.take (nn - 8) := by
    have := xorBytes_zeros_right (iv.take (nn - 8)); rw [ht] at this; exact this
  rw [hz, Relation.Fizz.zipWith_xor_comm (be _ _)]

/-- Distinct sequence numbers give distinct nonces for IVs of at least eight octets:
`Tls13.Spec.nonce_injective` through `createIV_eq_nonce`. -/
theorem createIV_inj {iv : Bytes} (hl : 8 ≤ iv.length) {s₁ s₂ : UInt64}
    (h : createIV s₁ iv = createIV s₂ iv) : s₁ = s₂ :=
  Tls13.Spec.nonce_injective hl (by rw [← createIV_eq_nonce hl, ← createIV_eq_nonce hl]; exact h)

theorem incrementSeq_ok {s s' : UInt64} (h : Model.Fizz.Hpke.incrementSeq s = .ok s') :
    s.toNat < 2 ^ 64 - 2 ∧ s'.toNat = s.toNat + 1 := by
  unfold Model.Fizz.Hpke.incrementSeq at h
  by_cases hs : 2 ^ 64 - 2 ≤ s.toNat
  · simp [hs] at h
  · simp only [hs, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine ⟨by omega, ?_⟩
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_ofNat]
    omega

/-- No nonce reuse with a base nonce of at least eight octets: the nonces of any run of
successful `seal`s on one context are pairwise
distinct, and each comes from a sequence number at or above the starting one. -/
theorem sealNonces_nodup {iv : Bytes} (hl : 8 ≤ iv.length) :
    ∀ (n : Nat) (seq : UInt64) (ns : List Bytes), Model.Fizz.Hpke.sealNonces iv n seq = .ok ns →
      ns.Nodup ∧ ∀ x ∈ ns, ∃ s : UInt64, seq.toNat ≤ s.toNat ∧ x = createIV s iv
  | 0, _, ns, h => by
    simp only [Model.Fizz.Hpke.sealNonces, Except.ok.injEq] at h
    subst h; simp
  | n + 1, seq, ns, h => by
    cases hi : Model.Fizz.Hpke.incrementSeq seq with
    | error e =>
      simp [Model.Fizz.Hpke.sealNonces, Model.Fizz.Hpke.sealOnce, hi, bind, Except.bind] at h
    | ok s' =>
      cases hr : Model.Fizz.Hpke.sealNonces iv n s' with
      | error e =>
        simp [Model.Fizz.Hpke.sealNonces, Model.Fizz.Hpke.sealOnce, hi, hr, bind, Except.bind] at h
      | ok rest =>
        simp only [Model.Fizz.Hpke.sealNonces, Model.Fizz.Hpke.sealOnce, hi, hr, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at h
        subst h
        obtain ⟨hlt, hs'⟩ := incrementSeq_ok hi
        obtain ⟨hnd, hmem⟩ := sealNonces_nodup hl n s' rest hr
        refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
        · intro hx
          obtain ⟨s, hs, hxs⟩ := hmem _ hx
          have := createIV_inj hl hxs
          subst this
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨seq, Nat.le_refl _, rfl⟩
          · obtain ⟨s, hs, hxs⟩ := hmem x hx
            exact ⟨s, by omega, hxs⟩

/-- RFC-permitted difference: Fizz's 64-bit counter refuses at `2^64 - 2`; RFC 9180 with
`Nn = 12` would continue to `2^96 - 1`. §5.2 allows a shorter sequence number that fails
before it overflows. -/
theorem seq_limit_stricter (key iv es : Bytes) :
    Model.Fizz.Hpke.incrementSeq (UInt64.ofNat (2 ^ 64 - 2)) =
        .error (.error "MessageLimitReachedError: When incrementing seqNum") ∧
      Spec.Hpke.incrementSeq 12 ⟨key, iv, 2 ^ 64 - 2, es⟩ = .ok ⟨key, iv, 2 ^ 64 - 1, es⟩ := by
  constructor
  · simp [Model.Fizz.Hpke.incrementSeq]
  · simp [Spec.Hpke.incrementSeq]

/-- At the limit `seal` has already encrypted under the current nonce when `incrementSeq`
refuses, and `seqNum_` stays put: a caller that ignores the error and seals again reuses that
nonce. RFC 9180's pseudocode has the same order and the same end state (the context is spent
once `MessageLimitReachedError` is raised); Fizz reaches it after `2^64 - 2` seals. -/
theorem seal_refused_keeps_seq (iv : Bytes) {s : UInt64} (hs : 2 ^ 64 - 2 ≤ s.toNat) :
    (Model.Fizz.Hpke.sealOnce iv s).1 = createIV s iv ∧
      (Model.Fizz.Hpke.sealOnce iv s).2 =
        .error (.error "MessageLimitReachedError: When incrementing seqNum") := by
  simp [Model.Fizz.Hpke.sealOnce, Model.Fizz.Hpke.incrementSeq, hs]

/-- `exportSecret` is RFC 9180 `Export` for a well-formed hash family (`F.WF`) and a
HashLen-sized exporter secret: the `toOption` results agree. -/
theorem exportSecret_eq (hF : F.WF) (s : Suite) (c : Spec.Hpke.Context)
    (hes : c.exporterSecret.length = (s.kdf.hash F).L) (exporterContext : Bytes) (L : Nat) :
    (Model.Fizz.Hpke.exportSecret (Hkdf.v1 (s.kdf.hash F)) c.exporterSecret exporterContext L s.id).toOption =
      (Spec.Hpke.exportSecret F s c exporterContext L).toOption := by
  obtain ⟨hw, hB, h32, h64⟩ := kdf_facts hF s.kdf
  have key := labeledExpand_toOption hw hB h64 hes s.id (utf8 "sec") exporterContext L
  unfold Model.Fizz.Hpke.exportSecret Spec.Hpke.exportSecret
  by_cases hL : 255 * (s.kdf.hash F).L < L
  · simp only [v1_hash, hL, ↓reduceIte]
    rw [← key]
    simp only [Hkdf.labeledExpand, v1_hash]
    split
    · rfl
    · simp [Relation.Fizz.expand_eq hw hB hes, Spec.expand, hL, Except.mapError, Except.toOption]
  · simp only [v1_hash, hL, ↓reduceIte]
    exact key

/-! ## DHKEM -/

/-- Built with the KEM's own KDF, Fizz's `ExtractAndExpand` is RFC 9180's,
for a well-formed hash family and a KEM other than X448. -/
theorem extractAndExpand_eq (hF : F.WF) {kem : KemId} (hk : kem ≠ .x448) (G : DhGroup Sk Pk)
    (dh kemContext : Bytes) :
    ∃ v, (DHKEM.mk kem (Hkdf.v1 (kem.kdf.hash F)) G).extractAndExpand dh kemContext = .ok v ∧
      Spec.Hpke.extractAndExpand F kem dh kemContext = .ok v := by
  obtain ⟨hw, hB, h32, h64⟩ := kdf_facts hF kem.kdf
  have hp := Spec.length_extract hw (some []) (versionLabel ++ kemSuiteId kem ++ utf8 "eae_prk" ++ dh)
  simp only [DHKEM.extractAndExpand, Spec.Hpke.extractAndExpand, generateKemSuiteId_eq hk, bind,
    Except.bind, labeledExtract_eq hw hB, v1_hash, nsecret_eq hF kem]
  exact ⟨_, labeledExpand_eq_value hw hB hp (by omega) (by omega) _ _ _,
    Spec.Hpke.labeledExpand_eq_value (by omega) (by omega) _ _ _ _⟩

/-- Built with the KEM's own KDF, `DHKEM::encap` is RFC 9180 `Encap`,
for a well-formed hash family and a KEM other than X448. -/
theorem encap_eq (hF : F.WF) {kem : KemId} (hk : kem ≠ .x448) (G : DhGroup Sk Pk) (skE : Sk)
    (pkR : Pk) :
    ((DHKEM.mk kem (Hkdf.v1 (kem.kdf.hash F)) G).encap skE pkR).toOption =
      (Spec.Hpke.encap F kem G skE pkR).toOption := by
  obtain ⟨v, h1, h2⟩ := extractAndExpand_eq hF hk G (G.dh skE pkR)
    (G.serialize (G.pk skE) ++ G.serialize pkR)
  simp only [DHKEM.encap, Spec.Hpke.encap, h1, h2, bind, Except.bind, pure, Except.pure,
    Except.toOption]

/-- Built with the KEM's own KDF, `DHKEM::decap` is RFC 9180 `Decap`,
for a well-formed hash family and a KEM other than X448. -/
theorem decap_eq (hF : F.WF) {kem : KemId} (hk : kem ≠ .x448) (G : DhGroup Sk Pk) (skR : Sk)
    (enc : Bytes) (pkE : Pk) :
    ((DHKEM.mk kem (Hkdf.v1 (kem.kdf.hash F)) G).decap skR enc pkE).toOption =
      (Spec.Hpke.decap F kem G enc pkE skR).toOption := by
  obtain ⟨v, h1, h2⟩ := extractAndExpand_eq hF hk G (G.dh skR pkE) (enc ++ G.serialize (G.pk skR))
  simp only [DHKEM.decap, Spec.Hpke.decap, h1, h2, Except.toOption]

/-- Built with the KEM's own KDF, `DHKEM::authEncap` is RFC 9180 `AuthEncap`,
for a well-formed hash family and a KEM other than X448. -/
theorem authEncap_eq (hF : F.WF) {kem : KemId} (hk : kem ≠ .x448) (G : DhGroup Sk Pk) (skE : Sk)
    (pkR : Pk) (skS : Sk) :
    ((DHKEM.mk kem (Hkdf.v1 (kem.kdf.hash F)) G).authEncap skE pkR skS).toOption =
      (Spec.Hpke.authEncap F kem G skE pkR skS).toOption := by
  obtain ⟨v, h1, h2⟩ := extractAndExpand_eq hF hk G (G.dh skE pkR ++ G.dh skS pkR)
    (G.serialize (G.pk skE) ++ G.serialize pkR ++ G.serialize (G.pk skS))
  simp only [DHKEM.authEncap, Spec.Hpke.authEncap, h1, h2, bind, Except.bind, pure, Except.pure,
    Except.toOption]

/-- Built with the KEM's own KDF, `DHKEM::authDecap` is RFC 9180 `AuthDecap`,
for a well-formed hash family and a KEM other than X448. -/
theorem authDecap_eq (hF : F.WF) {kem : KemId} (hk : kem ≠ .x448) (G : DhGroup Sk Pk) (skR : Sk)
    (enc : Bytes) (pkE pkS : Pk) :
    ((DHKEM.mk kem (Hkdf.v1 (kem.kdf.hash F)) G).authDecap skR enc pkE pkS).toOption =
      (Spec.Hpke.authDecap F kem G enc pkE skR pkS).toOption := by
  obtain ⟨v, h1, h2⟩ := extractAndExpand_eq hF hk G (G.dh skR pkE ++ G.dh skR pkS)
    (enc ++ G.serialize (G.pk skR) ++ G.serialize pkS)
  simp only [DHKEM.authDecap, Spec.Hpke.authDecap, h1, h2, Except.toOption]

/-- Divergence (bug candidate): Fizz ECH builds the DHKEM with the suite's KDF. Whenever that KDF is
not the KEM's own (for example the RFC 9180 Appendix A.4 suite,
DHKEM(P-256, HKDF-SHA256) with HKDF-SHA512), the KEM shared secret differs from RFC 9180's:
it is even a different length,
for a well-formed hash family and a KEM other than X448. -/
theorem caller_dhkem_diverges (hF : F.WF) {kem : KemId} (hk : kem ≠ .x448) {kdf : KdfId}
    (hne : kdf ≠ kem.kdf) (G : DhGroup Sk Pk) (dh kemContext : Bytes) :
    ∃ a b, (DHKEM.mk kem (Hkdf.v1 (callerDhkemHash F kem kdf)) G).extractAndExpand dh kemContext = .ok a ∧
      Spec.Hpke.extractAndExpand F kem dh kemContext = .ok b ∧ a.length ≠ b.length := by
  obtain ⟨hw, hB, h32, h64⟩ := kdf_facts hF kdf
  obtain ⟨hw', hB', h32', h64'⟩ := kdf_facts hF kem.kdf
  have hp := Spec.length_extract hw (some []) (versionLabel ++ kemSuiteId kem ++ utf8 "eae_prk" ++ dh)
  simp only [DHKEM.extractAndExpand, Spec.Hpke.extractAndExpand, generateKemSuiteId_eq hk, bind,
    Except.bind, labeledExtract_eq hw hB, callerDhkemHash, v1_hash, nsecret_eq hF kem]
  refine ⟨_, _, labeledExpand_eq_value hw hB hp (by omega) (by omega) _ _ _,
    Spec.Hpke.labeledExpand_eq_value (by omega) (by omega) _ _ _ _, ?_⟩
  rw [Spec.length_expandValue hw, Spec.length_expandValue hw']
  have := hF.len256; have := hF.len384; have := hF.len512
  cases kem <;> cases kdf <;> simp_all [KemId.kdf, KdfId.hash]

end Hkdf.Relation.Fizz.Hpke
