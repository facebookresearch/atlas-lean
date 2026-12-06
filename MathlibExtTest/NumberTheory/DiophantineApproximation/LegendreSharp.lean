/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.LegendreSharp
public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries

/-!
# Tests for the sharpness of Legendre's theorem

The counterexample `ξ = 3 / 2`, `q = 2` meets the non-strict bound with equality. The continued
fraction of `3 / 2` is `[1; 2]`, read off `GenContFract.of` here, and its convergents `1` and
`3 / 2`, computed from that expansion, never equal `2`; `2` is a convergent of the other expansion
`3 / 2 = [1; 1, 1]`, built by hand. For `ξ = 8 / 5 = [1; 1, 1, 2]` the bound for `q = 2` is
strict, so Legendre's theorem makes `2` a convergent of `8 / 5`; it is the first.
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.DiophantineApproximation.LegendreSharp

open GenContFract
open MathlibExt.NumberTheory.DiophantineApproximation.LegendreSharp

private theorem floor_three_halves : ⌊(3 / 2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]

private theorem inv_fract_three_halves : (Int.fract (3 / 2 : ℝ))⁻¹ = ((2 : ℤ) : ℝ) := by
  rw [Int.fract, floor_three_halves]
  norm_num

/-- The counterexample meets the non-strict bound with equality. -/
example : |(3 / 2 : ℝ) - ((2 : ℚ) : ℝ)| = 1 / (2 * ((2 : ℚ).den : ℝ) ^ 2) := by
  norm_num

/-- The continued fraction of `3 / 2` has integer part `1`. -/
example : (GenContFract.of (3 / 2 : ℝ)).h = 1 := by
  rw [of_h_eq_floor, floor_three_halves]
  norm_num

/-- The first partial quotient of `3 / 2` is `2` (with partial numerator `1`). -/
example : (GenContFract.of (3 / 2 : ℝ)).s.get? 0 = some ⟨1, 2⟩ := by
  have h : Int.fract (3 / 2 : ℝ) ≠ 0 := by
    rw [Int.fract, floor_three_halves]
    norm_num
  change (GenContFract.of (3 / 2 : ℝ)).s.head = _
  rw [of_s_head h, inv_fract_three_halves, Int.floor_intCast]
  norm_num

/-- The continued fraction of `3 / 2` stops after its first partial quotient: it is `[1; 2]`. -/
example : (GenContFract.of (3 / 2 : ℝ)).TerminatedAt 1 := by
  rw [terminatedAt_iff_s_none, of_s_succ, inv_fract_three_halves, of_s_of_int]
  rfl

/-- The zeroth convergent of `3 / 2` is `1`. -/
theorem convs_three_halves_zero : (GenContFract.of (3 / 2 : ℝ)).convs 0 = 1 := by
  rw [zeroth_conv_eq_h, of_h_eq_floor, floor_three_halves]
  norm_num

/-- Every later convergent of `3 / 2` is `3 / 2`. -/
theorem convs_three_halves_succ (n : ℕ) :
    (GenContFract.of (3 / 2 : ℝ)).convs (n + 1) = 3 / 2 := by
  rw [convs_succ, floor_three_halves, inv_fract_three_halves, of_convs_eq_convs', convs'_of_int]
  norm_num

/-- So `2` is no convergent of `3 / 2`: the instance `ξ = 3 / 2`, `q = 2` of the non-strict
statement fails. -/
example : ¬ (|(3 / 2 : ℝ) - ((2 : ℚ) : ℝ)| ≤ 1 / (2 * ((2 : ℚ).den : ℝ) ^ 2) →
    ∃ n, (GenContFract.of (3 / 2 : ℝ)).convs n = ((2 : ℚ) : ℝ)) := by
  intro h
  obtain ⟨n, hn⟩ := h (by norm_num)
  cases n with
  | zero => norm_num [convs_three_halves_zero] at hn
  | succ n => norm_num [convs_three_halves_succ] at hn

/-- The other expansion `3 / 2 = [1; 1, 1]`, which ends in `1` and so is not the one
`GenContFract.of` computes. -/
private noncomputable def otherExpansion : GenContFract ℝ :=
  ⟨1, Stream'.Seq.ofList [⟨1, 1⟩, ⟨1, 1⟩]⟩

/-- The expansion `[1; 1, 1]` stops after its second partial quotient. -/
example : otherExpansion.TerminatedAt 2 := rfl

/-- The last convergent of `[1; 1, 1]` is `3 / 2`, so it is an expansion of `3 / 2`. -/
example : otherExpansion.convs 2 = 3 / 2 := by
  have h₀ : otherExpansion.s.get? 0 = some ⟨1, 1⟩ := rfl
  have h₁ : otherExpansion.s.get? 1 = some ⟨1, 1⟩ := rfl
  rw [conv_eq_num_div_den, nums_recurrence h₁ zeroth_num_eq_h (first_num_eq h₀),
    dens_recurrence h₁ zeroth_den_eq_one (first_den_eq h₀)]
  simp [otherExpansion]
  norm_num

/-- The first convergent of `[1; 1, 1]` is `2`: read with this expansion, `2` is a convergent of
`3 / 2`. -/
example : otherExpansion.convs 1 = 2 := by
  have h₀ : otherExpansion.s.get? 0 = some ⟨1, 1⟩ := rfl
  rw [conv_eq_num_div_den, first_num_eq h₀, first_den_eq h₀]
  simp [otherExpansion]
  norm_num

/-- Contrast: for `ξ = 8 / 5` the bound for `q = 2` is strict. -/
example : |(8 / 5 : ℝ) - ((2 : ℚ) : ℝ)| < 1 / (2 * ((2 : ℚ).den : ℝ) ^ 2) := by
  norm_num

/-- So Legendre's theorem, `Real.exists_convs_eq_rat`, makes `2` a convergent of `8 / 5`. -/
example : ∃ n, (GenContFract.of (8 / 5 : ℝ)).convs n = ((2 : ℚ) : ℝ) :=
  Real.exists_convs_eq_rat (by norm_num)

/-- Indeed `2` is the first convergent of `8 / 5 = [1; 1, 1, 2]`, computed from the expansion. -/
example : (GenContFract.of (8 / 5 : ℝ)).convs 1 = 2 := by
  have h₁ : ⌊(8 / 5 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  have h₂ : (Int.fract (8 / 5 : ℝ))⁻¹ = 5 / 3 := by
    rw [Int.fract, h₁]
    norm_num
  have h₃ : ⌊(5 / 3 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  rw [convs_succ, h₁, h₂, zeroth_conv_eq_h, of_h_eq_floor, h₃]
  norm_num

/-- The theorem, stated for every real `ξ` and rational `q`. -/
example : ¬ ∀ (ξ : ℝ) (q : ℚ), |ξ - (q : ℝ)| ≤ 1 / (2 * (q.den : ℝ) ^ 2) →
    ∃ n, (GenContFract.of ξ).convs n = (q : ℝ) :=
  not_forall_exists_convs_eq_of_abs_sub_le

#print axioms not_forall_exists_convs_eq_of_abs_sub_le

end MathlibExtTest.NumberTheory.DiophantineApproximation.LegendreSharp
