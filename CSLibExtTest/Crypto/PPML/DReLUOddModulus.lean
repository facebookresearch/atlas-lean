/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PPML.DReLUOddModulus
public meta import CSLibExt.Crypto.PPML.DReLUOddModulus

/-!
# Examples of the sign test over an odd modulus

The kernel checks the case split for every pair of lifts when `n = 3, 5, 7, 9`, and the constant
comparison when `n = 5, 9`; compiled `#guard` checks repeat both for every odd `n < 40`. The sign
is bit `1` of the lift for `n = 3` and bit `2` for `n = 7`; for `n = 5` no bit gives it, as `6`
is no power of two. A `#guard` check compares the bit positions below `7` with the powers of two
for every odd `n < 64`. At `n = 16`, `drelu` agrees with the two's-complement DReLU of
`DReLUFromMSB` on every residue; at `n = 8` it says whether `Int.bmod` is nonnegative; and at
`n = 7` and `n = 8` it is the complement of `ShareDivision.negBit`.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.DReLUOddModulus

-- Item 1 of `sign_test` for every pair of lifts, for `n = 3, 5, 7, 9`.
private theorem case_split_three : ∀ a₀ < 3, ∀ a₁ < 3,
    drelu ((a₀ + a₁ : ℕ) : ZMod 3) =
      if wrap 3 a₀ a₁ then (true ^^ rt 3 a₀ a₁) else (true ^^ lt 3 a₀ a₁) := by
  decide

private theorem case_split_five : ∀ a₀ < 5, ∀ a₁ < 5,
    drelu ((a₀ + a₁ : ℕ) : ZMod 5) =
      if wrap 5 a₀ a₁ then (true ^^ rt 5 a₀ a₁) else (true ^^ lt 5 a₀ a₁) := by
  decide

private theorem case_split_seven : ∀ a₀ < 7, ∀ a₁ < 7,
    drelu ((a₀ + a₁ : ℕ) : ZMod 7) =
      if wrap 7 a₀ a₁ then (true ^^ rt 7 a₀ a₁) else (true ^^ lt 7 a₀ a₁) := by
  decide

private theorem case_split_nine : ∀ a₀ < 9, ∀ a₁ < 9,
    drelu ((a₀ + a₁ : ℕ) : ZMod 9) =
      if wrap 9 a₀ a₁ then (true ^^ rt 9 a₀ a₁) else (true ^^ lt 9 a₀ a₁) := by
  decide

-- Item 2 of `sign_test` for every pair of lifts, for `n = 5` and `n = 9`.
private theorem constant_five : ∀ a₀ < 5, ∀ a₁ < 5,
    ((5 - 1) / 2 < a₀ → lt 5 a₀ a₁ = true) ∧ (a₀ ≤ (5 - 1) / 2 → rt 5 a₀ a₁ = false) := by
  decide

private theorem constant_nine : ∀ a₀ < 9, ∀ a₁ < 9,
    ((9 - 1) / 2 < a₀ → lt 9 a₀ a₁ = true) ∧ (a₀ ≤ (9 - 1) / 2 → rt 9 a₀ a₁ = false) := by
  decide

-- Shares with lifts `4` and `3` of `2` modulo `5` wrap, `rt` is false, and DReLU of `2` is `1`.
private theorem wrap_example : wrap 5 4 3 = true ∧ rt 5 4 3 = false ∧ drelu (2 : ZMod 5) = true :=
  ⟨rfl, rfl, by
    rw [((sign_test (n := 5) ⟨2, rfl⟩).1 2 4 3 (by decide) (by decide) (by decide)).2 rfl]
    rfl⟩

-- Lifts `1` and `2` of `3` modulo `5` do not wrap, `lt` is true, and DReLU of `3` is `0`.
private theorem no_wrap_example :
    wrap 5 1 2 = false ∧ lt 5 1 2 = true ∧ drelu (3 : ZMod 5) = false :=
  ⟨rfl, rfl, by
    rw [((sign_test (n := 5) ⟨2, rfl⟩).1 3 1 2 (by decide) (by decide) (by decide)).1 rfl]
    rfl⟩

-- The sign is bit `1` of the lift for `n = 3` and bit `2` for `n = 7`.
private theorem sign_bit_three : ∀ a : ZMod 3, drelu a = !a.val.testBit 1 := by decide

private theorem sign_bit_seven : ∀ a : ZMod 7, drelu a = !a.val.testBit 2 := by decide

-- For `n = 5` no bit of the lift gives the sign, since `5 + 1` is no power of two.
private theorem no_sign_bit_five : ¬∃ i : ℕ, ∀ a : ZMod 5, drelu a = !a.val.testBit i := by
  intro h
  obtain ⟨k, hk⟩ := (sign_test (n := 5) ⟨2, rfl⟩).2.2.2.mp h
  rcases k with _ | _ | _ | k
  · simp at hk
  · simp at hk
  · simp at hk
  · rw [pow_succ, pow_succ, pow_succ] at hk
    omega

-- Every bit position of the lift misses the sign for `n = 5` at some residue, below width `3`.
private theorem sign_bit_misses_five : ∀ i < 3, ∃ a : ZMod 5, drelu a ≠ !a.val.testBit i := by
  decide

-- The two's-complement case of item 3 at width `4`: DReLU of `9` is the complement of bit `3`.
private theorem twos_complement_example : DReLUFromMSB.drelu 4 9 = !(9 % 2 ^ 4).testBit 3 :=
  (sign_test (n := 1) ⟨0, rfl⟩).2.2.1 4 (by decide) 9

-- At `n = 2 ^ 4`, `drelu` agrees with two's-complement DReLU on every residue.
private theorem agrees_sixteen :
    ∀ x : ℕ, x < 16 → drelu (x : ZMod 16) = DReLUFromMSB.drelu 4 x := by
  decide

-- DReLU says whether `Int.bmod` is nonnegative; at `n = 8` for every residue, the midpoint `4`
-- included, which both read as negative.
private theorem bmod_eight : ∀ a : ZMod 8, drelu a = decide (0 ≤ Int.bmod (a.val : ℤ) 8) := by
  decide

-- DReLU is the complement of `ShareDivision.negBit` at `n = 7` and at `n = 8`.
private theorem negBit_seven_eight : (∀ a : ZMod 7, drelu a = decide (ShareDivision.negBit a = 0)) ∧
    ∀ a : ZMod 8, drelu a = decide (ShareDivision.negBit a = 0) := by decide

-- Items 1 and 2 for every odd `n < 40` and every pair of lifts.
#guard (List.range 20).all fun j =>
  let n := 2 * j + 1
  (List.range n).all fun a₀ => (List.range n).all fun a₁ =>
    drelu ((a₀ + a₁ : ℕ) : ZMod n) ==
        (if wrap n a₀ a₁ then (true ^^ rt n a₀ a₁) else (true ^^ lt n a₀ a₁)) &&
      (!decide ((n - 1) / 2 < a₀) || lt n a₀ a₁) &&
      (!decide (a₀ ≤ (n - 1) / 2) || !rt n a₀ a₁)

-- For every odd `n < 64`, some bit position below `7` gives the sign exactly when `n + 1` is a
-- power of two.
#guard (List.range 32).all fun j =>
  let n := 2 * j + 1
  ((List.range 7).any fun i => (List.range n).all fun x => drelu (x : ZMod n) == !x.testBit i) ==
    [1, 3, 7, 15, 31, 63].contains n

end Cslib.Crypto.PPML.DReLUOddModulus
