/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq

/-!
# The sign of two additive shares from a comparison

For `2 ≤ ℓ`, let `a` be congruent to `a₀ + a₁` modulo `2 ^ ℓ`. Its top bit is the XOR of the
shares' top bits and the carry from their lower `ℓ - 1` bits. One strict unsigned comparison
of `2 ^ (ℓ - 1) - 1 - x₀` with `x₁`, where `x₀` and `x₁` are those low parts, gives the
carry. Given XOR shares of that comparison, the two local outputs reconstruct DReLU: true for
nonnegative two's-complement values, including zero. This is arithmetic correctness, not a
construction or a security proof of the comparison protocol.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[§3.2, Algorithm 2](https://arxiv.org/abs/2010.06457v1).
-/

@[expose] public section

namespace Cslib.Crypto.PPML.DReLUFromMSB

/-- At positive width `ℓ`, the top bit of `a` modulo `2 ^ ℓ` is one exactly when division of
the residue by `2 ^ (ℓ - 1)` gives one. At width zero the test is false. -/
def msb (ℓ a : ℕ) : Bool := a % 2 ^ ℓ / 2 ^ (ℓ - 1) == 1

/-- The low `ℓ - 1` bits of any natural representative `a`, as an unsigned integer. -/
def lowBits (ℓ a : ℕ) : ℕ := a % 2 ^ (ℓ - 1)

/-- For any width `ℓ`, the carry is true when the low parts of `a₀` and `a₁` sum to more than
`2 ^ (ℓ - 1) - 1`. -/
def lowCarry (ℓ a₀ a₁ : ℕ) : Bool :=
  decide (2 ^ (ℓ - 1) - 1 < lowBits ℓ a₀ + lowBits ℓ a₁)

/-- Decode `a` modulo `2 ^ ℓ` as a signed two's-complement integer (zero at width zero). -/
def toSigned (ℓ a : ℕ) : ℤ := (BitVec.ofNat ℓ a).toInt

/-- For any width `ℓ`, DReLU is true when the signed value of `a` is nonnegative. -/
def drelu (ℓ a : ℕ) : Bool := decide (0 ≤ toSigned ℓ a)

private theorem quotient_lt_two {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℕ) :
    a % 2 ^ ℓ / 2 ^ (ℓ - 1) < 2 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [Nat.mul_comm 2, Nat.two_pow_pred_mul_two hℓ]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- At positive width `ℓ`, dividing the residue of `a` to obtain its top digit agrees with
reading bit `ℓ - 1` of that residue. -/
theorem msb_eq_testBit {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℕ) :
    msb ℓ a = (a % 2 ^ ℓ).testBit (ℓ - 1) := by
  apply Bool.eq_iff_iff.mpr
  simp [msb, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt (quotient_lt_two hℓ a)]

private theorem msb_eq_bitVec {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℕ) :
    msb ℓ a = (BitVec.ofNat ℓ a).msb := by
  rw [msb_eq_testBit hℓ, BitVec.msb_eq_getLsbD_last]
  rfl

/-- For every width and representative, the low part is strictly less than `2 ^ (ℓ - 1)`. -/
theorem lowBits_lt (ℓ a : ℕ) : lowBits ℓ a < 2 ^ (ℓ - 1) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem mod_low (ℓ a : ℕ) : a % 2 ^ ℓ % 2 ^ (ℓ - 1) = lowBits ℓ a :=
  Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (Nat.sub_le ℓ 1))

/-- At positive width `ℓ`, the residue of any `a` is the weight of its top bit plus its
low `ℓ - 1` bits. -/
theorem residue_eq_msb_add_lowBits {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℕ) :
    a % 2 ^ ℓ = (if msb ℓ a then 2 ^ (ℓ - 1) else 0) + lowBits ℓ a := by
  have h := Nat.div_add_mod (a % 2 ^ ℓ) (2 ^ (ℓ - 1))
  rw [mod_low] at h
  have hq := quotient_lt_two hℓ a
  unfold msb
  generalize a % 2 ^ ℓ / 2 ^ (ℓ - 1) = q at h hq ⊢
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  · simpa using h.symm
  · simpa using h.symm

/-- For any width and shares, both inputs to the strict comparison fit in `ℓ - 1` bits. -/
theorem comparison_inputs_lt (ℓ a₀ a₁ : ℕ) :
    2 ^ (ℓ - 1) - 1 - lowBits ℓ a₀ < 2 ^ (ℓ - 1) ∧ lowBits ℓ a₁ < 2 ^ (ℓ - 1) := by
  have := Nat.two_pow_pos (ℓ - 1)
  exact ⟨by omega, lowBits_lt ℓ a₁⟩

/-- For any two representatives, the low-part sum exceeds the largest `ℓ - 1` bit value
iff party one's low part exceeds the complement of party zero's low part. -/
theorem carry_iff_comparison (ℓ a₀ a₁ : ℕ) :
    2 ^ (ℓ - 1) - 1 < lowBits ℓ a₀ + lowBits ℓ a₁ ↔
      2 ^ (ℓ - 1) - 1 - lowBits ℓ a₀ < lowBits ℓ a₁ := by
  have := lowBits_lt ℓ a₀
  omega

private theorem bitVec_carry_eq (ℓ a₀ a₁ : ℕ) :
    BitVec.carry (ℓ - 1) (BitVec.ofNat ℓ a₀) (BitVec.ofNat ℓ a₁) false = lowCarry ℓ a₀ a₁ := by
  simp only [BitVec.carry, BitVec.toNat_ofNat, mod_low, Bool.toNat_false, Nat.add_zero, lowCarry,
    decide_eq_decide]
  have := Nat.two_pow_pos (ℓ - 1)
  omega

/-- For width `ℓ ≥ 2`, the top bit of the ring sum is the XOR of the two shares' top bits
and the carry from their low parts, even if the sum wraps modulo `2 ^ ℓ`. -/
theorem msb_add {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a₀ a₁ : ℕ) :
    msb ℓ (a₀ + a₁) = (msb ℓ a₀ ^^ msb ℓ a₁ ^^ lowCarry ℓ a₀ a₁) := by
  have hpos : 0 < ℓ := by omega
  simp only [msb_eq_bitVec hpos, BitVec.ofNat_add, BitVec.msb_add, bitVec_carry_eq, Bool.xor_assoc]

/-- For every width and representative, DReLU is true exactly when the signed value is at
least zero; in particular the inequality is not strict. -/
theorem drelu_eq_true_iff (ℓ a : ℕ) : drelu ℓ a = true ↔ 0 ≤ toSigned ℓ a :=
  decide_eq_true_iff

/-- At positive width, DReLU of any representative is the complement of its top bit. -/
theorem drelu_eq_not_msb {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℕ) : drelu ℓ a = !msb ℓ a := by
  rw [msb_eq_bitVec hℓ, BitVec.msb_eq_toInt]
  apply Bool.eq_iff_iff.mpr
  rw [drelu_eq_true_iff]
  simp [toSigned]

/-- At every width `ℓ`, including zero, the signed representative lies in the closed interval
from `-2 ^ (ℓ - 1)` to `2 ^ (ℓ - 1) - 1`. -/
theorem toSigned_range (ℓ a : ℕ) :
    -(2 ^ (ℓ - 1) : ℤ) ≤ toSigned ℓ a ∧ toSigned ℓ a ≤ (2 ^ (ℓ - 1) : ℤ) - 1 :=
  ⟨BitVec.le_toInt _, Int.le_sub_one_of_lt BitVec.toInt_lt⟩

private theorem signed_of_bitVec {ℓ : ℕ} (x : BitVec ℓ) : toSigned ℓ x.toNat = x.toInt := by
  simp [toSigned, BitVec.ofNat_toNat]

/-- At any width, zero decodes to zero and DReLU is true there. -/
theorem drelu_zero (ℓ : ℕ) : toSigned ℓ 0 = 0 ∧ drelu ℓ 0 = true := by
  have h : toSigned ℓ 0 = 0 := BitVec.toInt_zero
  exact ⟨h, (drelu_eq_true_iff ℓ 0).mpr (by rw [h])⟩

/-- At positive width, the residue `2 ^ (ℓ - 1)` decodes to the minimum signed integer,
so DReLU there is false. -/
theorem drelu_min {ℓ : ℕ} (hℓ : 0 < ℓ) :
    toSigned ℓ (2 ^ (ℓ - 1)) = -(2 ^ (ℓ - 1) : ℤ) ∧ drelu ℓ (2 ^ (ℓ - 1)) = false := by
  have h := signed_of_bitVec (BitVec.intMin ℓ)
  rw [BitVec.toNat_intMin_of_pos hℓ, BitVec.toInt_intMin_of_pos hℓ] at h
  have hp : (0 : ℤ) < 2 ^ (ℓ - 1) := Int.pow_pos (by decide)
  exact ⟨h, by simp [drelu, h, hp]⟩

/-- At any width, the residue `2 ^ (ℓ - 1) - 1` decodes to that nonnegative integer,
so DReLU there is true. For positive widths this is the maximum signed value. -/
theorem drelu_max (ℓ : ℕ) :
    toSigned ℓ (2 ^ (ℓ - 1) - 1) = (2 ^ (ℓ - 1) : ℤ) - 1 ∧
      drelu ℓ (2 ^ (ℓ - 1) - 1) = true := by
  have h := signed_of_bitVec (BitVec.intMax ℓ)
  rw [BitVec.toNat_intMax, BitVec.toInt_intMax] at h
  refine ⟨h, (drelu_eq_true_iff ..).mpr ?_⟩
  rw [h]
  have hp : (0 : ℤ) < 2 ^ (ℓ - 1) := Int.pow_pos (by decide)
  omega

/-- For `ℓ ≥ 2`, DReLU of the sum of two shares is one XOR their top bits XOR the carry
from their low parts. -/
theorem drelu_add {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a₀ a₁ : ℕ) :
    drelu ℓ (a₀ + a₁) = (true ^^ (msb ℓ a₀ ^^ msb ℓ a₁ ^^ lowCarry ℓ a₀ a₁)) := by
  rw [Bool.true_xor, drelu_eq_not_msb (by omega), msb_add hℓ]

/-- For `ℓ ≥ 2`, suppose `a` is the sum of the shares modulo `2 ^ ℓ`, and `c₀`, `c₁` XOR
to the comparison of the complemented first low part with the second low part. Then the two
local outputs (top bit XOR comparison share XOR party index) XOR to DReLU of `a`. -/
theorem reconstruct_drelu {ℓ a a₀ a₁ : ℕ} (hℓ : 2 ≤ ℓ) (ha : a ≡ a₀ + a₁ [MOD 2 ^ ℓ])
    {c₀ c₁ : Bool} (hc : (c₀ ^^ c₁) = decide (2 ^ (ℓ - 1) - 1 - lowBits ℓ a₀ < lowBits ℓ a₁)) :
    ((msb ℓ a₀ ^^ c₀ ^^ false) ^^ (msb ℓ a₁ ^^ c₁ ^^ true)) = drelu ℓ a := by
  have hv : BitVec.ofNat ℓ a = BitVec.ofNat ℓ (a₀ + a₁) := BitVec.eq_of_toNat_eq ha
  have hd : drelu ℓ a = drelu ℓ (a₀ + a₁) :=
    congrArg (fun x : BitVec ℓ => decide (0 ≤ x.toInt)) hv
  have hc' : (c₀ ^^ c₁) = lowCarry ℓ a₀ a₁ :=
    hc.trans (decide_eq_decide.mpr (carry_iff_comparison ℓ a₀ a₁).symm)
  rw [hd, drelu_add hℓ, ← hc']
  rw [Bool.xor_false]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

end Cslib.Crypto.PPML.DReLUFromMSB
