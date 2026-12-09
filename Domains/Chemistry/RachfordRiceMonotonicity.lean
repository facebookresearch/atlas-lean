/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue


/-!
# Monotonicity of the Rachford–Rice function

For nonnegative normalized feed fractions and positive equilibrium ratios,
the declaration `Domains.Chemistry.rachford_rice_monotonicity` below gives the
derivative and endpoint values of the Rachford–Rice function. If a positive-feed
component has `K ≠ 1`, then the derivative is negative on `[0, 1]` and the function
is strictly decreasing on `[0, 1]`. Under this same hypothesis, there is an interior
root exactly when `g 0 > 0` and `g 1 < 0`, equivalently when both
`∑ i, z i * K i > 1` and `∑ i, z i / K i > 1`: continuity, through
`intermediate_value_Ioo'`, gives the 'if' direction, and strict decrease, comparing
`g β = 0` with `g 0` and `g 1`, gives the 'only if' direction. Strict decrease also gives
uniqueness of roots in `[0, 1]`. The theorem also
characterizes endpoint roots. If every positive-feed component has `K = 1`, the
function vanishes for every real argument.

## Main results

- `Domains.Chemistry.rachford_rice_monotonicity`: endpoint values and derivatives
  on `[0, 1]`; strict decrease on `[0, 1]`, interior-root criteria and root uniqueness
  under `∃ i, 0 < z i ∧ K i ≠ 1`; endpoint-root criteria (unconditionally); vanishing
  for every real argument when every positive-feed component has `K = 1`.

## Reference

M. Adewumi, *Phase Relations in Reservoir Engineering*, LibreTexts, §13.2,
[Objective Function and Newton–Raphson Procedure](https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Phase_Relations_in_Reservoir_Engineering_(Adewumi)/13%3A_Elementary_Vapor-Liquid_Equilibrium_II/13.02%3A_Objective_Function_and_Newton-Raphson_Procedure).
-/

public section

open scoped BigOperators
open Set

namespace Domains.Chemistry

/-- For finitely many components in the flash-balance setting, let the feed composition `z`
be nonnegative and normalized and the equilibrium ratios `K` be positive. The Rachford–Rice
function `g` has the displayed derivative on `[0, 1]` and the stated endpoint values.
If a positive-feed component has `K ≠ 1`, its derivative is negative and `g` is strictly
decreasing. An interior root exists exactly when `g 0 > 0` and `g 1 < 0`, equivalently when
both `∑ i, z i * K i > 1` and `∑ i, z i / K i > 1`; any root in `[0, 1]` is unique.
The endpoints are roots exactly when their respective sums equal one. If every positive-feed
component has `K = 1`, `g` vanishes for every real argument (using Lean's total real division),
so every vapour fraction in `[0, 1]` is a root.

Source: M. Adewumi, *Phase Relations in Reservoir Engineering*, LibreTexts, §13.2,
[Objective Function and Newton–Raphson Procedure](https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Phase_Relations_in_Reservoir_Engineering_(Adewumi)/13%3A_Elementary_Vapor-Liquid_Equilibrium_II/13.02%3A_Objective_Function_and_Newton-Raphson_Procedure).
Adewumi §13.2 gives the objective and its Newton update. The source does not prove the
monotonicity, endpoint and uniqueness criteria, or the all-real degenerate case stated here. -/
public theorem rachford_rice_monotonicity {ι : Type*} [Fintype ι]
    (z K : ι → ℝ) (hz₀ : ∀ i, 0 ≤ z i) (hz : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) :
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    let dg : ℝ → ℝ := fun β =>
      -(∑ i, z i * (K i - 1) ^ 2 / (1 + β * (K i - 1)) ^ 2)
    g 0 = (∑ i, z i * K i) - 1 ∧
    g 1 = 1 - ∑ i, z i / K i ∧
    (∀ β ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg β) β) ∧
    ((∃ i, 0 < z i ∧ K i ≠ 1) →
      StrictAntiOn g (Icc (0 : ℝ) 1) ∧
      (∀ β ∈ Icc (0 : ℝ) 1, dg β < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔ 0 < g 0 ∧ g 1 < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔
        1 < ∑ i, z i * K i ∧ 1 < ∑ i, z i / K i) ∧
      (∀ β₁ ∈ Icc (0 : ℝ) 1, ∀ β₂ ∈ Icc (0 : ℝ) 1,
        g β₁ = 0 → g β₂ = 0 → β₁ = β₂)) ∧
    (g 0 = 0 ↔ ∑ i, z i * K i = 1) ∧
    (g 1 = 0 ↔ ∑ i, z i / K i = 1) ∧
    ((∀ i, 0 < z i → K i = 1) → ∀ β : ℝ, g β = 0)
    := by
  intro g dg
  have hden (i : ι) (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1) :
      0 < 1 + β * (K i - 1) := by
    by_cases hi : 1 ≤ K i
    · nlinarith [mul_nonneg hβ.1 (sub_nonneg.mpr hi)]
    · nlinarith [hK i, mul_nonneg (sub_nonneg.mpr hβ.2)
        (sub_nonneg.mpr (le_of_not_ge hi))]
  have hg₀ : g 0 = (∑ i, z i * K i) - 1 := by
    dsimp [g]
    simp only [zero_mul, add_zero, div_one]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hz]
  have hg₁ : g 1 = 1 - ∑ i, z i / K i := by
    calc
      g 1 = ∑ i, (z i - z i / K i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [one_mul, add_sub_cancel]
        rw [mul_sub, mul_one, sub_div, mul_div_cancel_right₀ _ (hK i).ne']
      _ = 1 - ∑ i, z i / K i := by rw [Finset.sum_sub_distrib, hz]
  have hderiv (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1) : HasDerivAt g (dg β) β := by
    have hi (i : ι) :
        HasDerivAt (fun t : ℝ => z i * (K i - 1) / (1 + t * (K i - 1)))
          (-(z i * (K i - 1) ^ 2 / (1 + β * (K i - 1)) ^ 2)) β := by
      convert (hasDerivAt_const β (z i * (K i - 1))).fun_div
        ((hasDerivAt_const β (1 : ℝ)).add
          ((hasDerivAt_id β).mul_const (K i - 1))) (hden i β hβ).ne' using 1 <;> dsimp
      ring
    simpa only [Finset.sum_neg_distrib] using (HasDerivAt.fun_sum fun i _ => hi i)
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun β hβ => (hderiv β hβ).continuousAt.continuousWithinAt
  refine ⟨hg₀, hg₁, hderiv, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, hzi, hKi⟩
    have hneg (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1) : dg β < 0 := by
      apply neg_neg_of_pos
      apply Finset.sum_pos'
      · intro j _
        exact div_nonneg (mul_nonneg (hz₀ j) (sq_nonneg _)) (sq_nonneg _)
      · exact ⟨i, Finset.mem_univ i, div_pos
          (mul_pos hzi (sq_pos_of_ne_zero (sub_ne_zero.mpr hKi)))
          (sq_pos_of_ne_zero (hden i β hβ).ne')⟩
    have hanti : StrictAntiOn g (Icc (0 : ℝ) 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) hcont
      intro β hβ
      rw [(hderiv β (interior_subset hβ)).deriv]
      exact hneg β (interior_subset hβ)
    have hroot : (∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔ 0 < g 0 ∧ g 1 < 0 := by
      constructor
      · rintro ⟨β, hβ, hzero⟩
        have hleft := hanti (by constructor <;> norm_num) (Ioo_subset_Icc_self hβ) hβ.1
        have hright := hanti (Ioo_subset_Icc_self hβ) (by constructor <;> norm_num) hβ.2
        rw [hzero] at hleft hright
        exact ⟨hleft, hright⟩
      · rintro ⟨hleft, hright⟩
        exact intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨hright, hleft⟩
    refine ⟨hanti, hneg, hroot, ?_, ?_⟩
    · rw [hroot, hg₀, hg₁]
      constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
    · intro β₁ hβ₁ β₂ hβ₂ h₁ h₂
      exact hanti.injOn hβ₁ hβ₂ (h₁.trans h₂.symm)
  · rw [hg₀, sub_eq_zero]
  · rw [hg₁, sub_eq_zero, eq_comm]
  · intro hdeg β
    apply Finset.sum_eq_zero
    intro i _
    by_cases hzi : z i = 0
    · simp [hzi]
    · have hKi := hdeg i (lt_of_le_of_ne (hz₀ i) (Ne.symm hzi))
      simp [hKi]

end Domains.Chemistry
