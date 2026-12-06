/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst `QuicInteger` conforms to RFC 9000 §16

With its default `atMost`, `decodeQuicInteger` computes Appendix A.1 `ReadVarint` on
every cursor, so it reads exactly the Table 4 encodings; `encodeQuicInteger` emits the
shortest Table 4 encoding and fails exactly at 2^62.
-/

namespace Quic.Relation

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Mvfst Quic.Spec

private theorem byte_facts : ∀ n : Fin 256,
    ((UInt8.ofNat n.val >>> 6) &&& 0x03).toNat = n.val / 64 ∧
    ((1 : UInt8) <<< ((UInt8.ofNat n.val >>> 6) &&& 0x03)).toNat = 2 ^ (n.val / 64) ∧
    (UInt8.ofNat n.val &&& 0x3f).toNat = n.val % 64 := by
  decide +kernel

private theorem byte_facts' (b : UInt8) :
    ((b >>> 6) &&& 0x03).toNat = b.toNat / 64 ∧
    ((1 : UInt8) <<< ((b >>> 6) &&& 0x03)).toNat = 2 ^ (b.toNat / 64) ∧
    (b &&& 0x3f).toNat = b.toNat % 64 := by
  have h := byte_facts ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at h
  exact h

private theorem mod_head (b A X : Nat) (hA : A < X) :
    (b * X + A) % (64 * X) = b % 64 * X + A := by
  have hb : b * X = b % 64 * X + b / 64 * (64 * X) := by
    conv => lhs; rw [← Nat.mod_add_div b 64]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  have hlt : b % 64 * X + A < 64 * X := by
    have : b % 64 * X ≤ 63 * X := Nat.mul_le_mul_right _ (by omega_nc)
    omega_nc
  rw [hb, Nat.add_assoc, Nat.add_comm (b / 64 * (64 * X)), ← Nat.add_assoc,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- The word arithmetic after `tryPull`: masking the two prefix bits and shifting
right by `(8 - n) * 8` keeps the low `8n - 2` bits of the big-endian value. -/
private theorem load_mask_shift (bytes : List UInt8) (h1 : 1 ≤ bytes.length)
    (h8 : bytes.length ≤ 8) :
    ((loadBigEndian bytes &&& ~~~((0b11 : UInt64) <<< 62)) >>>
        ((8 - bytes.length) <<< 3).toUInt64).toNat =
      accumulate 0 bytes % 2 ^ (8 * bytes.length - 2) := by
  have hF := accumulate_lt bytes
  have hC : 2 ^ 62 = 2 ^ (8 * bytes.length - 2) * 2 ^ (8 * (8 - bytes.length)) := by
    rw [← Nat.pow_add]; congr 1; omega_nc
  have hN : 256 ^ bytes.length * 2 ^ (8 * (8 - bytes.length)) = 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega_nc
  have hlt : accumulate 0 bytes * 2 ^ (8 * (8 - bytes.length)) < 2 ^ 64 := by
    rw [← hN]; exact Nat.mul_lt_mul_of_pos_right hF (Nat.pow_pos (by decide))
  have hmask : ~~~((0b11 : UInt64) <<< 62) = 0x3FFFFFFFFFFFFFFF := by decide
  have hshift : (((8 - bytes.length) <<< 3).toUInt64).toNat % 64 = 8 * (8 - bytes.length) := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]; omega_nc
  have hload : (loadBigEndian bytes).toNat =
      accumulate 0 bytes * 2 ^ (8 * (8 - bytes.length)) := by
    rw [loadBigEndian, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt
  rw [hmask, UInt64.toNat_shiftRight, UInt64.toNat_and, hshift, Nat.shiftRight_eq_div_pow, hload,
    show (0x3FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 62 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, hC, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-- `decodeQuicInteger` (default `atMost`) is Appendix A.1 `ReadVarint`, returning the
number of bytes consumed: same accept/reject decision, value and unread suffix. -/
theorem decodeQuicInteger_eq_readVarint (cursor : List UInt8) :
    decodeQuicInteger cursor =
      (readVarint cursor).map fun r => ((UInt64.ofNat r.1, cursor.length - r.2.length), r.2) := by
  match cursor with
  | [] => rfl
  | b :: data =>
    obtain ⟨hvt, hbe, hlow⟩ := byte_facts' b
    have hb := b.toNat_lt
    have hvt0 : ((b >>> 6) &&& 0x03) = 0 ↔ b.toNat / 64 = 0 := by
      rw [← UInt8.toNat_inj, hvt]; rfl
    simp only [decodeQuicInteger, readVarint, List.length_cons, List.headD_cons,
      Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, hvt0, hbe,
      Nat.and_two_pow_sub_one_eq_mod (n := 6), foldl_shiftLeft_eq_accumulate,
      show (2 : Nat) ^ 6 = 64 from rfl]
    have hk : b.toNat / 64 < 4 := by omega_nc
    have h8 : ¬ (8 : UInt64) < ((1 : UInt8) <<< ((b >>> 6) &&& 0x03)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64, hbe]
      rcases (by omega_nc : b.toNat / 64 = 0 ∨ b.toNat / 64 = 1 ∨ b.toNat / 64 = 2 ∨
        b.toNat / 64 = 3) with h | h | h | h <;> simp [h]
    have hc : ¬((8 : UInt64) = 0 ∨ data.length + 1 < 1) := by
      rintro (h | h)
      · exact absurd h (by decide)
      · omega_nc
    rw [ite_eq_right hc]
    by_cases h0 : b.toNat / 64 = 0
    · simp only [h0, ite_true, Nat.pow_zero, Nat.sub_self, Nat.not_lt_zero, ite_false,
        List.take_zero, List.drop_zero, List.drop_one, List.tail_cons, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, and_true]
      refine ⟨?_, by omega_nc⟩
      apply UInt64.toNat_inj.mp
      rw [UInt8.toNat_toUInt64, hlow, UInt64.toNat_ofNat']
      simp only [accumulate, List.foldl_nil]
      omega_nc
    · rw [ite_eq_right h0]
      simp only [h8, or_false]
      generalize hk' : b.toNat / 64 = k at hk h0
      have hn : 2 ^ k = 2 ^ k - 1 + 1 := (Nat.succ_pred_eq_of_pos (Nat.pow_pos (by decide))).symm
      by_cases hlen : data.length < 2 ^ k - 1
      · rw [ite_eq_left (by omega_nc), ite_eq_left hlen]; rfl
      · rw [ite_eq_right (by omega_nc), ite_eq_right hlen]
        generalize hm : 2 ^ k - 1 = m at hn hlen
        have hmid : (data.take m).length = m := List.length_take_of_le (by omega_nc)
        have htake : List.take (2 ^ k) (b :: data) = b :: data.take m := by
          rw [hn, List.take_succ_cons]
        have hlen' : (List.take (2 ^ k) (b :: data)).length = 2 ^ k := by
          rw [htake, List.length_cons, hmid, hn]
        have hval := load_mask_shift (List.take (2 ^ k) (b :: data)) (by omega_nc)
          (by rcases (by omega_nc : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> simp_all)
        have hacc := accumulate_eq b.toNat (data.take m)
        have hacc' := accumulate_eq (b.toNat % 64) (data.take m)
        have hA := accumulate_lt (data.take m)
        rw [hmid] at hacc hacc' hA
        have hpow : 2 ^ (8 * 2 ^ k - 2) = 64 * 256 ^ m := by
          rw [← hm]
          rcases (by omega_nc : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> decide
        rw [hlen', hpow, htake,
          show accumulate 0 (b :: data.take m) = accumulate b.toNat (data.take m) by
            simp [accumulate],
          hacc, mod_head _ _ _ hA] at hval
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · apply UInt64.toNat_inj.mp
          have hlt : b.toNat % 64 * 256 ^ m + accumulate 0 (data.take m) < 2 ^ 64 := by
            have : b.toNat % 64 * 256 ^ m ≤ 63 * 256 ^ m := Nat.mul_le_mul_right _ (by omega_nc)
            have h256 : 256 ^ m ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by
              rcases (by omega_nc : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> omega_nc)
            have : (256 : Nat) ^ 7 = 2 ^ 56 := rfl
            omega_nc
          rw [htake, hval, UInt64.toNat_ofNat', hacc', Nat.mod_eq_of_lt hlt]
        · rw [List.length_drop]; omega_nc
        · rw [hn, List.drop_succ_cons]

/-- mvfst accepts exactly the Table 4 encodings, reports their length, and returns
the unread suffix: it never reads past the encoded integer or the buffer. -/
theorem decodeQuicInteger_eq_some_iff (cursor rest : List UInt8) (value : UInt64) (n : Nat) :
    decodeQuicInteger cursor = some ((value, n), rest) ↔
      ∃ k, Fits k value.toNat ∧ n = 2 ^ k ∧ cursor = encodeVarint k value.toNat ++ rest := by
  rw [decodeQuicInteger_eq_readVarint]
  constructor
  · intro h
    obtain ⟨⟨v, r⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨hval, hn⟩, hrest⟩ := he
    subst hrest
    have hv := readVarint_lt hr
    have hv' : value.toNat = v := by rw [← hval, UInt64.toNat_ofNat']; omega_nc
    obtain ⟨k, hfit, hcur⟩ := (readVarint_eq_some_iff _ _ _).1 hr
    have hlen : cursor.length = 2 ^ k + r.length := by
      rw [hcur, List.length_append, encodeVarint, length_bigEndian]
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [hv']; exact hfit
    · rw [← hn, hlen, Nat.add_sub_cancel]
    · rw [hv']; exact hcur
  · rintro ⟨k, hfit, rfl, rfl⟩
    rw [(readVarint_eq_some_iff _ _ _).2 ⟨k, hfit, rfl⟩]
    simp [encodeVarint, length_bigEndian, UInt64.ofNat_toNat]

/-- `decodeQuicIntegerLength` is Table 4's length column. -/
theorem decodeQuicIntegerLength_eq (firstByte : UInt8) :
    (decodeQuicIntegerLength firstByte).toNat = 2 ^ (firstByte.toNat / 64) :=
  (byte_facts' firstByte).2.1

private theorem or_high {v i : Nat} (c : Nat) (h : v < 2 ^ i) :
    v ||| 2 ^ i * c = 2 ^ i * c + v := by
  rw [Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt h c).symm

private theorem helper_eq (value : UInt64) (k : Nat) (hk : k < 4) (h : Fits k value.toNat) :
    (match k with
      | 0 => encodeOneByte value | 1 => encodeTwoBytes value
      | 2 => encodeFourBytes value | _ => encodeEightBytes value) =
      (2 ^ k, encodeVarint k value.toNat) := by
  obtain ⟨-, hv⟩ := h
  rcases (by omega_nc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [encodeOneByte, encodeTwoBytes, encodeFourBytes, encodeEightBytes, writeBE16,
      writeBE32, writeBE64, encodeVarint, bigEndian, Prod.mk.injEq, List.cons.injEq,
      and_true, true_and, Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.zero_mul,
      Nat.one_mul, Nat.zero_add] at hv ⊢ <;>
    repeat' apply And.intro
  · apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']; omega_nc
  all_goals
    apply UInt8.toNat_inj.mp
    first
    | have hor : value.toNat % 2 ^ 16 ||| 16384 = 16384 + value.toNat := by
        rw [Nat.mod_eq_of_lt (show value.toNat < 2 ^ 16 by omega_nc)]
        exact or_high (i := 14) 1 (by omega_nc)
      simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_or,
        UInt64.toNat_toUInt16, UInt16.toNat_ofNat, UInt8.toNat_ofNat', Nat.reduceMod,
        Nat.reducePow, hor, Nat.shiftRight_eq_div_pow] <;> omega_nc
    | have hor : value.toNat % 2 ^ 32 ||| 2147483648 = 2147483648 + value.toNat := by
        rw [Nat.mod_eq_of_lt (show value.toNat < 2 ^ 32 by omega_nc)]
        exact or_high (i := 30) 2 (by omega_nc)
      simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_or,
        UInt64.toNat_toUInt32, UInt32.toNat_ofNat, UInt8.toNat_ofNat', Nat.reduceMod,
        Nat.reducePow, hor, Nat.shiftRight_eq_div_pow] <;> omega_nc
    | have hor : value.toNat ||| 13835058055282163712 = 13835058055282163712 + value.toNat :=
        or_high (i := 62) 3 (by omega_nc)
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_or,
        UInt64.toNat_ofNat, UInt8.toNat_ofNat', Nat.reduceMod, Nat.reducePow, hor,
        Nat.shiftRight_eq_div_pow] <;> omega_nc

private theorem limits (value : UInt64) :
    (value ≤ kOneByteLimit ↔ value.toNat < 2 ^ 6) ∧ (value ≤ kTwoByteLimit ↔ value.toNat < 2 ^ 14) ∧
    (value ≤ kFourByteLimit ↔ value.toNat < 2 ^ 30) ∧
    (value ≤ kEightByteLimit ↔ value.toNat < 2 ^ 62) := by
  simp only [UInt64.le_iff_toNat_le, kOneByteLimit, kTwoByteLimit, kFourByteLimit,
    kEightByteLimit, UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  omega_nc

/-- `encodeQuicInteger` writes the shortest Table 4 encoding below 2^62 and returns
`INTERNAL_ERROR` from 2^62 up. -/
theorem encodeQuicInteger_eq (value : UInt64) :
    encodeQuicInteger value =
      if value.toNat < 2 ^ 62 then
        .ok (2 ^ minimalTwoMsb value.toNat, encodeVarint (minimalTwoMsb value.toNat) value.toNat)
      else .error .INTERNAL_ERROR := by
  obtain ⟨h1, h2, h4, h8⟩ := limits value
  by_cases c62 : value.toNat < 2 ^ 62
  · have hfit := fits_minimalTwoMsb c62
    have hh := helper_eq value _ hfit.1 hfit
    simp only [encodeQuicInteger, h1, h2, h4, h8, c62, ite_true]
    unfold minimalTwoMsb at hh ⊢
    by_cases c6 : value.toNat < 2 ^ 6
    · simp only [c6, ite_true] at hh ⊢; exact congrArg Except.ok hh
    by_cases c14 : value.toNat < 2 ^ 14
    · simp only [c6, c14, ite_true, ite_false] at hh ⊢; exact congrArg Except.ok hh
    by_cases c30 : value.toNat < 2 ^ 30
    · simp only [c6, c14, c30, ite_true, ite_false] at hh ⊢; exact congrArg Except.ok hh
    · simp only [c6, c14, c30, ite_false] at hh ⊢; exact congrArg Except.ok hh
  · simp only [encodeQuicInteger, h1, h2, h4, h8, c62, ite_false]
    rw [ite_eq_right (by omega_nc), ite_eq_right (by omega_nc), ite_eq_right (by omega_nc)]

/-- `getQuicIntegerSize` is the length `encodeQuicInteger` writes. -/
theorem getQuicIntegerSize_eq (value : UInt64) :
    getQuicIntegerSize value =
      if value.toNat < 2 ^ 62 then .ok (2 ^ minimalTwoMsb value.toNat)
      else .error .INTERNAL_ERROR := by
  obtain ⟨h1, h2, h4, h8⟩ := limits value
  simp only [getQuicIntegerSize, minimalTwoMsb, h1, h2, h4, h8]
  by_cases c6 : value.toNat < 2 ^ 6 <;> by_cases c14 : value.toNat < 2 ^ 14 <;>
    by_cases c30 : value.toNat < 2 ^ 30 <;> by_cases c62 : value.toNat < 2 ^ 62 <;>
    simp only [c6, c14, c30, c62, ite_true, ite_false] <;> first | rfl | omega_nc

/-- The fixed-size overload writes the Table 4 encoding of the requested length (§16
allows non-minimal lengths) and aborts when the value does not fit it. -/
theorem encodeQuicIntegerSized_eq (value : UInt64) (twoMsb : Nat) (hk : twoMsb < 4) :
    encodeQuicIntegerSized value (2 ^ twoMsb) =
      if value.toNat < 2 ^ (8 * 2 ^ twoMsb - 2) then
        .ok (.ok (2 ^ twoMsb, encodeVarint twoMsb value.toNat))
      else .error .checkFailed := by
  obtain ⟨h1, h2, h4, h8⟩ := limits value
  by_cases c : value.toNat < 2 ^ (8 * 2 ^ twoMsb - 2)
  · have hh := helper_eq value _ hk ⟨hk, c⟩
    rw [ite_eq_left c]
    rcases (by omega_nc : twoMsb = 0 ∨ twoMsb = 1 ∨ twoMsb = 2 ∨ twoMsb = 3) with
      rfl | rfl | rfl | rfl <;>
    simp only [encodeQuicIntegerSized, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
      Int.reducePow, h1, h2, h4, h8] at c hh ⊢ <;>
    simp only [c, ite_true] <;> exact congrArg (Except.ok ∘ Except.ok) hh
  · rw [ite_eq_right c]
    rcases (by omega_nc : twoMsb = 0 ∨ twoMsb = 1 ∨ twoMsb = 2 ∨ twoMsb = 3) with
      rfl | rfl | rfl | rfl <;>
    simp only [encodeQuicIntegerSized, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
      Int.reducePow, h1, h2, h4, h8] at c ⊢ <;>
    simp only [c, ite_false]

/-- An integer the encoder writes decodes back to itself and its length, leaving any
following bytes unread. -/
theorem decodeQuicInteger_encodeQuicInteger (value : UInt64) (h : value.toNat < 2 ^ 62)
    (rest : List UInt8) :
    ∃ n bytes, encodeQuicInteger value = .ok (n, bytes) ∧
      decodeQuicInteger (bytes ++ rest) = some ((value, n), rest) := by
  refine ⟨_, _, by rw [encodeQuicInteger_eq, ite_eq_left h], ?_⟩
  exact (decodeQuicInteger_eq_some_iff _ _ _ _).2 ⟨_, fits_minimalTwoMsb h, rfl, rfl⟩

end Quic.Relation
