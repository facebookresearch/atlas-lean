/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith

/-!
# RFC 9000 §16: variable-length integers

Table 4 and the Appendix A.1 sample decoder (Figure 45). Values are natural
numbers and bytes are octets in network byte order (§17).
-/

namespace Quic.Spec


/-- The `n` least significant bytes of `w`, most significant first. -/
def bigEndian : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, w => UInt8.ofNat (w / 256 ^ n % 256) :: bigEndian n w

/-- Table 4: the row whose 2MSB field is `twoMsb` (< 4) is `2 ^ twoMsb` bytes long and
carries `8 * 2 ^ twoMsb - 2` usable bits (6, 14, 30 or 62). -/
def Fits (twoMsb value : Nat) : Prop :=
  twoMsb < 4 ∧ value < 2 ^ (8 * 2 ^ twoMsb - 2)

/-- §16: the two most significant bits of the first byte hold the base-2 logarithm of
the length in bytes; the value fills the remaining bits in network byte order. -/
def encodeVarint (twoMsb value : Nat) : List UInt8 :=
  bigEndian (2 ^ twoMsb) (twoMsb * 2 ^ (8 * 2 ^ twoMsb - 2) + value)

/-- The shortest Table 4 row whose range contains `value`. §16 requires the shortest
encoding only for the Frame Type field (§12.4). -/
def minimalTwoMsb (value : Nat) : Nat :=
  if value < 2 ^ 6 then 0 else if value < 2 ^ 14 then 1 else if value < 2 ^ 30 then 2 else 3

/-- Appendix A.1 `ReadVarint` (Figure 45) on a finite byte sequence. `none` means
`data.next_byte()` ran out of input; otherwise the value and the unread suffix. -/
def readVarint : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | v :: data =>
    let length := 1 <<< (v.toNat >>> 6)
    if data.length < length - 1 then none
    else some ((data.take (length - 1)).foldl (fun v b => (v <<< 8) + b.toNat) (v.toNat &&& 0x3f),
      data.drop (length - 1))

/-! ## Big-endian accumulation -/

/-- The fold behind `ReadVarint`, with `v << 8` written `v * 256`. -/
def accumulate (acc : Nat) (bytes : List UInt8) : Nat :=
  bytes.foldl (fun v b => v * 256 + b.toNat) acc

theorem accumulate_eq (acc : Nat) (bytes : List UInt8) :
    accumulate acc bytes = acc * 256 ^ bytes.length + accumulate 0 bytes := by
  induction bytes generalizing acc with
  | nil => simp [accumulate]
  | cons b bytes ih =>
    simp only [accumulate, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    simp only [Nat.mul_add, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
      Nat.mul_comm]
    omega_nc

theorem accumulate_lt (bytes : List UInt8) : accumulate 0 bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [accumulate]
  | cons b bytes ih =>
    have h := accumulate_eq b.toNat bytes
    simp only [accumulate, List.foldl_cons, List.length_cons, Nat.zero_mul,
      Nat.zero_add] at h ih ⊢
    rw [h, Nat.pow_succ]
    have hb := b.toNat_lt
    have : b.toNat * 256 ^ bytes.length ≤ 255 * 256 ^ bytes.length :=
      Nat.mul_le_mul_right _ (by omega_nc)
    omega_nc

theorem length_bigEndian (n w : Nat) : (bigEndian n w).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bigEndian, ih]

private theorem toNat_byte (w : Nat) : (UInt8.ofNat (w % 256)).toNat = w % 256 := by
  simp only [UInt8.toNat_ofNat']; omega_nc

theorem accumulate_bigEndian (acc n w : Nat) :
    accumulate acc (bigEndian n w) = acc * 256 ^ n + w % 256 ^ n := by
  induction n generalizing acc with
  | zero => simp [bigEndian, accumulate, Nat.mod_one]
  | succ n ih =>
    have hmod : w % (256 ^ n * 256) = w % 256 ^ n + 256 ^ n * (w / 256 ^ n % 256) :=
      Nat.mod_mul
    simp only [accumulate, bigEndian, List.foldl_cons] at ih ⊢
    rw [ih, toNat_byte, Nat.pow_succ, hmod]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
    omega_nc

theorem bigEndian_mod (n w : Nat) : bigEndian n (w % 256 ^ n) = bigEndian n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have hdiv : w % (256 ^ n * 256) / 256 ^ n = w / 256 ^ n % 256 :=
      Arith.mod_mul_div w (256 ^ n) 256 (Nat.pow_pos (by decide))
    have hlow : w % (256 ^ n * 256) % 256 ^ n = w % 256 ^ n :=
      Nat.mod_mul_right_mod w (256 ^ n) 256
    simp only [bigEndian, Nat.pow_succ, hdiv, Nat.mod_mod, List.cons.injEq, true_and]
    rw [← ih (w % (256 ^ n * 256)), hlow, ih]

theorem bigEndian_accumulate (bytes : List UInt8) :
    bigEndian bytes.length (accumulate 0 bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    have hlt := accumulate_lt bytes
    have hpos : 0 < 256 ^ bytes.length := Nat.pow_pos (by decide)
    have h0 : accumulate 0 (b :: bytes) = b.toNat * 256 ^ bytes.length + accumulate 0 bytes := by
      rw [show accumulate 0 (b :: bytes) = accumulate (0 * 256 + b.toNat) bytes from rfl,
        accumulate_eq, Nat.zero_mul, Nat.zero_add]
    have hd : (b.toNat * 256 ^ bytes.length + accumulate 0 bytes) / 256 ^ bytes.length
        = b.toNat := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hm : (b.toNat * 256 ^ bytes.length + accumulate 0 bytes) % 256 ^ bytes.length
        = accumulate 0 bytes := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [List.length_cons, h0]
    simp only [bigEndian]
    rw [hd, Nat.mod_eq_of_lt b.toNat_lt, ← bigEndian_mod, hm, ih, UInt8.ofNat_toNat]

/-! ## Characterization of `ReadVarint` -/

theorem foldl_shiftLeft_eq_accumulate (acc : Nat) (bytes : List UInt8) :
    bytes.foldl (fun v b => (v <<< 8) + b.toNat) acc = accumulate acc bytes := by
  simp only [accumulate, Nat.shiftLeft_eq]

private theorem twoMsb_pow (k : Nat) (hk : k < 4) :
    2 ^ (8 * 2 ^ k - 2) = 64 * 256 ^ (2 ^ k - 1) := by
  rcases (by omega_nc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

/-- `ReadVarint` returns `value` and `rest` exactly when the consumed bytes are a
Table 4 encoding of `value`: decoding inverts §16 encoding and accepts nothing else. -/
theorem readVarint_eq_some_iff (bytes rest : List UInt8) (value : Nat) :
    readVarint bytes = some (value, rest) ↔
      ∃ twoMsb, Fits twoMsb value ∧ bytes = encodeVarint twoMsb value ++ rest := by
  constructor
  · intro h
    match bytes, h with
    | v :: data, h =>
      have hv := v.toNat_lt
      simp only [readVarint, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft,
        Nat.and_two_pow_sub_one_eq_mod (n := 6), foldl_shiftLeft_eq_accumulate] at h
      split at h
      · contradiction
      · rename_i hlen
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hk : v.toNat / 2 ^ 6 < 4 := by omega_nc
        have hL : 2 ^ (v.toNat / 2 ^ 6) = 2 ^ (v.toNat / 2 ^ 6) - 1 + 1 :=
          (Nat.succ_pred_eq_of_pos (Nat.pow_pos (by decide))).symm
        generalize hk' : v.toNat / 2 ^ 6 = k at hk hL hlen ⊢
        generalize hm : 2 ^ k - 1 = m at hL hlen ⊢
        have hmid : (data.take m).length = m := List.length_take_of_le (by omega_nc)
        have hlt := accumulate_lt (data.take m)
        rw [hmid] at hlt
        have hpos : 0 < 256 ^ m := Nat.pow_pos (by decide)
        have hval := accumulate_eq (v.toNat % 2 ^ 6) (data.take m)
        rw [hmid] at hval
        have hle : v.toNat % 2 ^ 6 * 256 ^ m ≤ 63 * 256 ^ m :=
          Nat.mul_le_mul_right _ (by omega_nc)
        have hpow : 2 ^ (8 * 2 ^ k - 2) = 64 * 256 ^ m := by rw [← hm]; exact twoMsb_pow k hk
        refine ⟨k, ⟨hk, by rw [hpow, hval]; omega_nc⟩, ?_⟩
        rw [encodeVarint, hpow, hL]
        simp only [bigEndian]
        have hsum : k * (64 * 256 ^ m) + accumulate (v.toNat % 2 ^ 6) (data.take m)
            = accumulate 0 (data.take m) + (v.toNat % 2 ^ 6 + 64 * k) * 256 ^ m := by
          rw [hval]
          simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
          omega_nc
        have hd : (k * (64 * 256 ^ m) + accumulate (v.toNat % 2 ^ 6) (data.take m)) / 256 ^ m
            = v.toNat := by
          rw [hsum, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]
          omega_nc
        have hw : (k * (64 * 256 ^ m) + accumulate (v.toNat % 2 ^ 6) (data.take m)) % 256 ^ m
            = accumulate 0 (data.take m) := by
          rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        have hbe : bigEndian m (accumulate 0 (data.take m)) = data.take m := by
          have := bigEndian_accumulate (data.take m); rwa [hmid] at this
        rw [hd, Nat.mod_eq_of_lt hv, UInt8.ofNat_toNat, ← bigEndian_mod, hw, hbe,
          List.cons_append, List.take_append_drop]
  · rintro ⟨k, ⟨hk, hlt⟩, rfl⟩
    have hpow := twoMsb_pow k hk
    have hL : 2 ^ k = 2 ^ k - 1 + 1 := (Nat.succ_pred_eq_of_pos (Nat.pow_pos (by decide))).symm
    generalize hm : 2 ^ k - 1 = m at hL hpow
    rw [hpow] at hlt
    have hpos : 0 < 256 ^ m := Nat.pow_pos (by decide)
    have hq : value / 256 ^ m < 64 := Arith.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hsum : k * (64 * 256 ^ m) + value = value + 64 * k * 256 ^ m := by
      simp only [Nat.mul_assoc, Nat.mul_comm]; omega_nc
    have hd : (k * (64 * 256 ^ m) + value) / 256 ^ m = 64 * k + value / 256 ^ m := by
      rw [hsum, Nat.add_mul_div_right _ _ hpos]
      omega_nc
    have hb : (UInt8.ofNat ((k * (64 * 256 ^ m) + value) / 256 ^ m % 256)).toNat
        = 64 * k + value / 256 ^ m := by
      rw [hd, UInt8.toNat_ofNat']; generalize value / 256 ^ m = q at hq; omega_nc
    have hk' : (64 * k + value / 256 ^ m) / 2 ^ 6 = k := by
      generalize value / 256 ^ m = q at hq; omega_nc
    have hr : (64 * k + value / 256 ^ m) % 2 ^ 6 = value / 256 ^ m := by
      generalize value / 256 ^ m = q at hq; omega_nc
    rw [encodeVarint, hpow, hL]
    simp only [bigEndian, List.cons_append, readVarint]
    rw [hb, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod (n := 6),
      foldl_shiftLeft_eq_accumulate, List.length_append, length_bigEndian, hk', hr, hm,
      List.take_left' (length_bigEndian _ _), List.drop_left' (length_bigEndian _ _),
      ite_eq_right (by omega_nc), accumulate_bigEndian, hsum, Nat.add_mul_mod_self_right]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    rw [Nat.mul_comm]; exact Nat.div_add_mod value (256 ^ m)

/-- Every decoded value fits 62 bits (Table 4's largest row). -/
theorem readVarint_lt {bytes rest : List UInt8} {value : Nat}
    (h : readVarint bytes = some (value, rest)) : value < 2 ^ 62 := by
  obtain ⟨k, ⟨hk, hlt⟩, -⟩ := (readVarint_eq_some_iff _ _ _).1 h
  rcases (by omega_nc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp at hlt <;> omega_nc

/-- `minimalTwoMsb` picks a row that fits every value below 2^62 ... -/
theorem fits_minimalTwoMsb {value : Nat} (h : value < 2 ^ 62) :
    Fits (minimalTwoMsb value) value := by
  unfold minimalTwoMsb Fits
  split <;> (try split) <;> (try split) <;> simp_all <;> omega_nc

/-- ... and no shorter row fits. -/
theorem minimalTwoMsb_le {twoMsb value : Nat} (h : Fits twoMsb value) :
    minimalTwoMsb value ≤ twoMsb := by
  obtain ⟨hk, hv⟩ := h
  unfold minimalTwoMsb
  rcases (by omega_nc : twoMsb = 0 ∨ twoMsb = 1 ∨ twoMsb = 2 ∨ twoMsb = 3) with
    rfl | rfl | rfl | rfl <;>
    simp at hv <;> split <;> (try split) <;> (try split) <;> omega_nc

end Quic.Spec
