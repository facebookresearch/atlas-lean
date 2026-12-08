/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.PacketNumber
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.PacketNumber

/-!
# mvfst packet numbers against RFC 9000 §17.1 and Appendix A

The decoder agrees with Appendix A.3 on every reachable input except one tie per
field width. For the distance to the base it is given, the encoder picks the A.2
length as corrected by erratum 9281; with the base mvfst passes it meets both §17.1
MUSTs. Encoding then decoding returns the packet number whenever the packet was not
overtaken.
-/

namespace Quic.Relation

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Mvfst

private theorem and_clear_low (x k : Nat) (hx : x < 2 ^ 64) (hk : k ≤ 64) :
    x &&& (2 ^ 64 - 1 - (2 ^ k - 1)) = x / 2 ^ k * 2 ^ k := by
  have hpk : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h : 2 ^ 64 - 1 - (2 ^ k - 1) = (2 ^ (64 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, ← Nat.pow_add, Nat.one_mul, Nat.sub_add_cancel hk]; omega_nc
  rw [h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : k ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases h64 : i < 64
    · simp [hi, show i - k < 64 - k by omega_nc]
    · have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega_nc))
      simp [hi, show ¬(i - k < 64 - k) by omega_nc, Nat.testBit_lt_two_pow hlt]
  · simp [hi]

private theorem bytes_cases (bytes : UInt64) (hb : 1 ≤ bytes.toNat ∧ bytes.toNat ≤ 4) :
    bytes = 1 ∨ bytes = 2 ∨ bytes = 3 ∨ bytes = 4 := by
  rcases (by omega_nc : bytes.toNat = 1 ∨ bytes.toNat = 2 ∨ bytes.toNat = 3 ∨ bytes.toNat = 4)
    with h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))

private theorem win_facts (b : UInt64) (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) :
    ((1 : UInt64) <<< (8 * b)).toNat = 2 ^ (8 * b.toNat) ∧
    (((1 : UInt64) <<< (8 * b)) >>> 1).toNat = 2 ^ (8 * b.toNat) / 2 ∧
    (~~~(((1 : UInt64) <<< (8 * b)) - 1)).toNat = 2 ^ 64 - 1 - (2 ^ (8 * b.toNat) - 1) := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- On every input mvfst can see, `decodePacketNumber` returns the Appendix A.3 value,
except at the single tie `expected = pn_hwin`, `truncated = 0` (see
`decodePacketNumber_tie`). `largestPn < 2^62` covers every expected number
`1 + largestRecvdPacketNum` (QuicReadCodec.cpp) for a valid largest packet number. -/
theorem decodePacketNumber_eq_spec (encoded bytes : UInt64) (largestPn : Nat)
    (hb : 1 ≤ bytes.toNat ∧ bytes.toNat ≤ 4) (he : encoded.toNat < 2 ^ (8 * bytes.toNat))
    (hl : largestPn < 2 ^ 62)
    (htie : ¬(largestPn + 1 = 2 ^ (8 * bytes.toNat) / 2 ∧ encoded.toNat = 0)) :
    decodePacketNumber encoded bytes (UInt64.ofNat (largestPn + 1)) =
      .ok (UInt64.ofNat (Spec.decodePacketNumber largestPn encoded.toNat (8 * bytes.toNat))) := by
  have hcases := bytes_cases bytes hb
  have hb4 : bytes ≤ 4 := by rw [UInt64.le_iff_toNat_le]; exact hb.2
  obtain ⟨hw, hh, hn⟩ := win_facts bytes hcases
  have hE : (UInt64.ofNat (largestPn + 1)).toNat = largestPn + 1 := by
    rw [UInt64.toNat_ofNat']; omega_nc
  have hc : ((UInt64.ofNat (largestPn + 1) &&& ~~~(((1 : UInt64) <<< (8 * bytes)) - 1)) |||
      encoded).toNat =
      (largestPn + 1) / 2 ^ (8 * bytes.toNat) * 2 ^ (8 * bytes.toNat) + encoded.toNat := by
    rw [UInt64.toNat_or, UInt64.toNat_and, hn, hE,
      and_clear_low (largestPn + 1) (8 * bytes.toNat) (by omega_nc) (by omega_nc), Nat.mul_comm,
      Nat.two_pow_add_eq_or_of_lt he]
  have hcand := Spec.candidate_eq (largestPn + 1) encoded.toNat (8 * bytes.toNat) he
  have h62 : ((1 : UInt64) <<< 62).toNat = 2 ^ 62 := rfl
  unfold decodePacketNumber Spec.decodePacketNumber
  rw [ite_eq_left hb4]
  simp only [Nat.one_shiftLeft, hcand]
  generalize ((1 : UInt64) <<< (8 * bytes)) = win at hw hh hn hc ⊢
  generalize UInt64.ofNat (largestPn + 1) = expected at hE hc ⊢
  generalize (expected &&& ~~~(win - 1)) ||| encoded = cand at hc ⊢
  have hsub : (expected - (win >>> 1)).toNat =
      (2 ^ 64 - 2 ^ (8 * bytes.toNat) / 2 + (largestPn + 1)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, hh, hE]
  have hadd : (expected + (win >>> 1)).toNat =
      (largestPn + 1 + 2 ^ (8 * bytes.toNat) / 2) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hE, hh]
  have hlim : (((1 : UInt64) <<< 62) - win).toNat = 2 ^ 62 - 2 ^ (8 * bytes.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, h62, hw]; exact Nat.pow_le_pow_right (by decide) (by omega_nc)),
      h62, hw]
  have hplus : (cand + win).toNat = (cand.toNat + 2 ^ (8 * bytes.toNat)) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hw]
  have hminus : (cand - win).toNat = (2 ^ 64 - 2 ^ (8 * bytes.toNat) + cand.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, hw]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le, hh, hw, hc,
    hsub, hadd, hlim, hE]
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceSub] at hc he htie hplus hminus ⊢ <;>
    split <;> split <;> (try split) <;> (try split) <;>
    first
    | omega_nc
    | (rw [Except.ok.injEq]; apply UInt64.toNat_inj.mp
       rw [UInt64.toNat_ofNat']
       (first | rw [hplus, hc] | rw [hminus, hc] | rw [hc]) <;> omega_nc)

/-- The divergence: at `expected_pn = pn_hwin` with truncated value 0, the window
`(0, pn_win]` contains only `pn_win`, which A.3 returns; mvfst's extra guard
`expectedNextPacketNum > packetNumHalfWin` makes it return 0. Both lie `pn_hwin` from
the expected number, so §17.1's normative "closest" does not decide between them. -/
theorem decodePacketNumber_tie : ∀ bytes ∈ [(1 : UInt64), 2, 3, 4],
    decodePacketNumber 0 bytes (UInt64.ofNat (2 ^ (8 * bytes.toNat) / 2)) = .ok 0 ∧
    Spec.decodePacketNumber (2 ^ (8 * bytes.toNat) / 2 - 1) 0 (8 * bytes.toNat) =
      2 ^ (8 * bytes.toNat) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

private theorem mask_facts (len : Nat) (h1 : 1 ≤ len) (h4 : len ≤ 4) :
    (((1 : UInt64) <<< (len * 8).toUInt64) - 1).toNat = 2 ^ (8 * len) - 1 := by
  rcases (by omega_nc : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4) with rfl | rfl | rfl | rfl <;> decide

/-- `encodePacketNumber` in `Nat`, for `base ≤ packetNum < 2^62`: the length is 1 when the
distance to `base` is 0 and otherwise the A.2 length (erratum 9281) of that distance;
the `MVCHECK(lengthInBytes <= 4)` aborts beyond 4 bytes; the result keeps the low bytes.
A.2's own count before any acknowledgment, `full_pn + 1`, is not this distance
(`QuicTest.PacketNumber.no_ack_sample_length` in `Examples/PacketNumber.lean`). -/
theorem encodePacketNumber_eq (packetNum base : PacketNum) (hle : base ≤ packetNum)
    (hpn : packetNum.toNat < 2 ^ 62) :
    encodePacketNumber packetNum base =
      let d := packetNum.toNat - base.toNat
      let len := if d = 0 then 1 else Spec.encodedLength d
      if len ≤ 4 then .ok ⟨UInt64.ofNat (Spec.truncate packetNum.toNat len), len⟩
      else .error .checkFailed := by
  have hd : (packetNum - base).toNat = packetNum.toNat - base.toNat :=
    UInt64.toNat_sub_of_le _ _ hle
  have htw : ((packetNum - base) * 2).toNat = 2 * (packetNum.toNat - base.toNat) := by
    rw [UInt64.toNat_mul, hd]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega_nc
  have hres : ∀ len, 1 ≤ len → len ≤ 4 →
      (⟨packetNum &&& (((1 : UInt64) <<< (len * 8).toUInt64) - 1), len⟩ :
        PacketNumEncodingResult) = ⟨UInt64.ofNat (Spec.truncate packetNum.toNat len), len⟩ := by
    intro len h1 h4
    congr 1
    apply UInt64.toNat_inj.mp
    have h64 : 2 ^ (8 * len) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega_nc)
    rw [UInt64.toNat_and, mask_facts len h1 h4, Nat.and_two_pow_sub_one_eq_mod, Spec.truncate,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (Nat.mod_lt _ (Nat.two_pow_pos _)) h64)]
  unfold encodePacketNumber bitWidth
  simp only []
  by_cases h0 : packetNum.toNat - base.toNat = 0
  · have hz : (packetNum - base) * 2 = 0 := UInt64.toNat_inj.mp (by rw [htw, h0]; rfl)
    simp only [hz, h0, ite_true]
    rw [ite_eq_left (show (1 : Nat) ≤ 4 by decide), ite_eq_left (show (1 : Nat) ≤ 4 by decide)]
    exact congrArg Except.ok (hres 1 (by decide) (by decide))
  · have hne : (packetNum - base) * 2 ≠ 0 := by
      intro h; have := congrArg UInt64.toNat h
      rw [htw, show (0 : UInt64).toNat = 0 from rfl] at this; omega_nc
    have hlog := Nat.log2_two_mul h0
    simp only [hne, h0, ite_false, htw, hlog, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      Nat.shiftRight_eq_div_pow, Spec.encodedLength]
    have hlen : (Nat.log2 (packetNum.toNat - base.toNat) + 1 + 1 + 7) / 2 ^ 3 =
        (Nat.log2 (packetNum.toNat - base.toNat) + 1) / 8 + 1 := by omega_nc
    rw [hlen]
    by_cases h4 : (Nat.log2 (packetNum.toNat - base.toNat) + 1) / 8 + 1 ≤ 4
    · simp only [h4, ite_true]
      exact congrArg Except.ok (hres _ (by omega_nc) h4)
    · simp only [h4, ite_false]

/-- Every length mvfst emits meets the §17.1 MUST for its base and is the shortest such
length; the encoder aborts exactly when no length of at most 4 bytes meets it. -/
theorem encodePacketNumber_spec (packetNum base : PacketNum) (hle : base ≤ packetNum)
    (hpn : packetNum.toNat < 2 ^ 62) :
    (∀ r, encodePacketNumber packetNum base = .ok r →
      1 ≤ r.length ∧ r.length ≤ 4 ∧
      Spec.LengthSuffices r.length (packetNum.toNat - base.toNat) ∧
      (∀ bytes, 1 ≤ bytes → Spec.LengthSuffices bytes (packetNum.toNat - base.toNat) →
        r.length ≤ bytes) ∧
      r.result.toNat = Spec.truncate packetNum.toNat r.length) ∧
    (encodePacketNumber packetNum base = .error .checkFailed ↔
      2 ^ 31 ≤ packetNum.toNat - base.toNat) := by
  rw [encodePacketNumber_eq packetNum base hle hpn]
  have htr : ∀ len, (UInt64.ofNat (Spec.truncate packetNum.toNat len)).toNat =
      Spec.truncate packetNum.toNat len := fun len => by
    rw [UInt64.toNat_ofNat', Spec.truncate]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (by have := packetNum.toNat_lt; omega_nc))
  simp only []
  by_cases h0 : packetNum.toNat - base.toNat = 0
  · simp only [h0, ite_true]
    rw [ite_eq_left (show (1 : Nat) ≤ 4 by decide)]
    refine ⟨fun r hr => ?_, ⟨fun h => (by cases h), fun h => by omega_nc⟩⟩
    obtain rfl := Except.ok.inj hr
    exact ⟨Nat.le_refl _, by show (1 : Nat) ≤ 4; decide,
      by show 2 * 0 < 2 ^ (8 * 1); decide,
      fun _ h _ => h, htr 1⟩
  · simp only [h0, ite_false]
    obtain ⟨hs, hmin⟩ := Spec.encodedLength_spec _ (Nat.pos_of_ne_zero h0)
    have h31 : Spec.encodedLength (packetNum.toNat - base.toNat) ≤ 4 ↔
        packetNum.toNat - base.toNat < 2 ^ 31 := by
      rw [Spec.encodedLength, ← Nat.log2_lt h0]; omega_nc
    by_cases h4 : Spec.encodedLength (packetNum.toNat - base.toNat) ≤ 4
    · rw [ite_eq_left h4]
      refine ⟨fun r hr => ?_, ⟨fun h => (by cases h), fun h => absurd (h31.mp h4) (by omega_nc)⟩⟩
      obtain rfl := Except.ok.inj hr
      exact ⟨by unfold Spec.encodedLength; omega_nc, h4, hs, fun b _ hb => hmin b hb, htr _⟩
    · rw [ite_eq_right h4]
      exact ⟨fun r hr => (by cases hr), ⟨fun _ => by have := mt h31.mpr h4; omega_nc, fun _ => rfl⟩⟩

private theorem min_eq (a b : UInt64) : min a b = if a ≤ b then a else b := rfl

theorem getPacketNumberEncodingBase_le (largestAckedByPeer : Option PacketNum)
    (thr : UInt32) (packetNum : PacketNum) :
    getPacketNumberEncodingBase largestAckedByPeer thr packetNum ≤ packetNum := by
  unfold getPacketNumberEncodingBase
  simp only [UInt64.le_iff_toNat_le]
  split
  · simp
  · rename_i h
    have hs : (packetNum - 2 * thr.toUInt64).toNat =
        packetNum.toNat - (2 * thr.toUInt64).toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega_nc)
    rw [min_eq]
    split <;> rename_i h' <;> rw [UInt64.le_iff_toNat_le] at h' <;> omega_nc

theorem getPacketNumberEncodingBase_acked (la : PacketNum) (thr : UInt32) (packetNum : PacketNum) :
    getPacketNumberEncodingBase (some la) thr packetNum ≤ la := by
  unfold getPacketNumberEncodingBase
  simp only [Option.getD_some, UInt64.le_iff_toNat_le]
  split
  · simp
  · rw [min_eq]; split <;> rename_i h' <;> rw [UInt64.le_iff_toNat_le] at h' <;> omega_nc

theorem getPacketNumberEncodingBase_none (thr : UInt32) (packetNum : PacketNum) :
    getPacketNumberEncodingBase none thr packetNum = 0 := by
  unfold getPacketNumberEncodingBase
  simp only [Option.getD_none]
  split
  · rfl
  · rw [min_eq, ite_eq_left (by rw [UInt64.le_iff_toNat_le]; exact Nat.zero_le _)]

/-- With the base mvfst computes, every encoding it produces meets both §17.1 MUSTs:
before any acknowledgment the full packet number is sent, and afterwards the length
represents more than twice the distance to the largest acknowledged packet number. -/
theorem encodePacketNumber_meets_17_1 (largestAckedByPeer : Option PacketNum) (thr : UInt32)
    (packetNum : PacketNum) (hpn : packetNum.toNat < 2 ^ 62) (r : PacketNumEncodingResult)
    (hok : encodePacketNumber packetNum
      (getPacketNumberEncodingBase largestAckedByPeer thr packetNum) = .ok r) :
    (largestAckedByPeer = none → r.result = packetNum) ∧
    (∀ la, largestAckedByPeer = some la → la ≤ packetNum →
      Spec.LengthSuffices r.length (packetNum.toNat - la.toNat)) := by
  have hle := getPacketNumberEncodingBase_le largestAckedByPeer thr packetNum
  obtain ⟨-, -, hs, -, hres⟩ := (encodePacketNumber_spec _ _ hle hpn).1 r hok
  refine ⟨fun hn => ?_, fun la hla hlp => ?_⟩
  · subst hn
    rw [getPacketNumberEncodingBase_none] at hs
    simp only [Spec.LengthSuffices, show (0 : UInt64).toNat = 0 from rfl, Nat.sub_zero] at hs
    apply UInt64.toNat_inj.mp
    rw [hres, Spec.truncate, Nat.mod_eq_of_lt (by omega_nc)]
  · subst hla
    have hb := getPacketNumberEncodingBase_acked la thr packetNum
    rw [UInt64.le_iff_toNat_le] at hb hlp
    unfold Spec.LengthSuffices at hs ⊢
    omega_nc

/-- Before any packet arrives the expected number is 0 (QuicReadCodec.cpp) and the field
is taken as the full packet number. -/
theorem decodePacketNumber_first (encoded bytes : UInt64)
    (hb : 1 ≤ bytes.toNat ∧ bytes.toNat ≤ 4) (he : encoded.toNat < 2 ^ (8 * bytes.toNat)) :
    decodePacketNumber encoded bytes 0 = .ok encoded := by
  have hb4 : bytes ≤ 4 := by rw [UInt64.le_iff_toNat_le]; exact hb.2
  obtain ⟨hw, hh, -⟩ := win_facts bytes (bytes_cases bytes hb)
  unfold decodePacketNumber
  rw [ite_eq_left hb4]
  simp only [UInt64.zero_and, UInt64.zero_or, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    gt_iff_lt, ge_iff_le, hw, hh, show (0 : UInt64).toNat = 0 from rfl]
  split
  · omega_nc
  · split
    · omega_nc
    · rfl

/-- §17.1 end to end: when the receiver's largest received packet number is at least the
encoding base (the receiver has every packet the sender saw acknowledged) and below the
packet number (the packet was not overtaken), mvfst decodes what mvfst encoded. -/
theorem decodePacketNumber_encodePacketNumber (packetNum base : PacketNum) (largestRecvd : Nat)
    (r : PacketNumEncodingResult) (hpn : packetNum.toNat < 2 ^ 62)
    (hbase : base.toNat ≤ largestRecvd) (hrecv : largestRecvd < packetNum.toNat)
    (hok : encodePacketNumber packetNum base = .ok r) :
    decodePacketNumber r.result r.length.toUInt64 (UInt64.ofNat (largestRecvd + 1)) =
      .ok packetNum := by
  have hle : base ≤ packetNum := by rw [UInt64.le_iff_toNat_le]; omega_nc
  obtain ⟨h1, h4, hs, -, hres⟩ := (encodePacketNumber_spec _ _ hle hpn).1 r hok
  have hlen : r.length.toUInt64.toNat = r.length := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega_nc
  have hmod : r.result.toNat < 2 ^ (8 * r.length) := by
    rw [hres, Spec.truncate]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold Spec.LengthSuffices at hs
  unfold Spec.truncate at hres
  have hw : r.length = 1 ∨ r.length = 2 ∨ r.length = 3 ∨ r.length = 4 := by omega_nc
  rw [decodePacketNumber_eq_spec _ _ _ (by rw [hlen]; omega_nc) (by rw [hlen]; exact hmod)
      (by omega_nc) (by rw [hlen]; rcases hw with h | h | h | h <;> rw [h] at hs hres ⊢ <;>
        simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceDiv] at hs hres ⊢ <;> omega_nc),
    hlen, Spec.decodePacketNumber_eq_of_window _ _ _ packetNum.toNat
      (by omega_nc) hmod hres.symm
      (by rcases hw with h | h | h | h <;> rw [h] <;> simp only [Nat.reducePow, Nat.reduceMul,
        Nat.reduceDiv] <;> omega_nc)
      (by rcases hw with h | h | h | h <;> rw [h] at hs ⊢ <;> simp only [Nat.reducePow,
        Nat.reduceMul, Nat.reduceDiv] at hs ⊢ <;> omega_nc)
      hpn, UInt64.ofNat_toNat]

/-- At its call site the decoder's preconditions hold: the field is 1-4 bytes long and its
big-endian value fits in it. -/
theorem parsePacketNumber_eq (initialByte : UInt8) (range : List UInt8)
    (expected : PacketNum) :
    1 ≤ parsePacketNumberLength initialByte ∧ parsePacketNumberLength initialByte ≤ 4 ∧
    Spec.accumulate 0 (range.take (parsePacketNumberLength initialByte)) <
      2 ^ (8 * parsePacketNumberLength initialByte) ∧
    parsePacketNumber initialByte range expected =
      (decodePacketNumber
        (UInt64.ofNat (Spec.accumulate 0 (range.take (parsePacketNumberLength initialByte))))
        (parsePacketNumberLength initialByte).toUInt64 expected).map
        (·, parsePacketNumberLength initialByte) := by
  have hlen : (initialByte &&& 0x03).toNat < 4 := by
    rw [UInt8.toNat_and]; exact Nat.and_lt_two_pow _ (by decide : (0x03 : UInt8).toNat < 2 ^ 2)
  have hacc := Spec.accumulate_lt (range.take (parsePacketNumberLength initialByte))
  have htake := List.length_take_le (parsePacketNumberLength initialByte) range
  have hpow : 256 ^ (range.take (parsePacketNumberLength initialByte)).length ≤
      2 ^ (8 * parsePacketNumberLength initialByte) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega_nc)
  refine ⟨by simp [parsePacketNumberLength], by unfold parsePacketNumberLength; omega_nc,
    by omega_nc, ?_⟩
  have h32 : 2 ^ (8 * parsePacketNumberLength initialByte) ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by decide) (by unfold parsePacketNumberLength; omega_nc)
  have hA32 : Spec.accumulate 0 (range.take (parsePacketNumberLength initialByte)) < 2 ^ 32 := by
    omega_nc
  have hA64 : Spec.accumulate 0 (range.take (parsePacketNumberLength initialByte)) < 2 ^ 64 := by
    omega_nc
  have hv : (UInt32.ofNat
      (Spec.accumulate 0 (range.take (parsePacketNumberLength initialByte)))).toUInt64 =
      UInt64.ofNat (Spec.accumulate 0 (range.take (parsePacketNumberLength initialByte))) := by
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hA32,
      Nat.mod_eq_of_lt hA64]
  unfold parsePacketNumber
  exact congrArg (fun x => Except.map (·, parsePacketNumberLength initialByte)
    (decodePacketNumber x _ expected)) hv

end Quic.Relation
