/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The distance identity for a projection onto a hyperplane

Let `x' = x - ((⟪a, x⟫ - b) / ‖a‖²) a` be the projection of `x` onto the hyperplane `⟪a, ·⟫ = b`. For any
`x⋆` with `⟪a, x⋆⟫ = b + r`,
`‖x' - x⋆‖² = ‖x - x⋆‖² - ⟪a, x - x⋆⟫² / ‖a‖² + r² / ‖a‖²`
(the basic step identity of the Kaczmarz method with a residual `r`).

## Main declarations

* `norm_sub_projection_hyperplane_sub_sq`
-/

@[expose] public section

open InnerProductSpace

/-- In a real inner product space, for a nonzero normal `a ≠ 0` and `⟪a, x⋆⟫ = b + r`, the
projection `x' = x - ((⟪a, x⟫ - b) / ‖a‖²) • a` satisfies
`‖x' - x⋆‖² = ‖x - x⋆‖² - ⟪a, x - x⋆⟫² / ‖a‖² + r² / ‖a‖²`. -/
theorem norm_sub_projection_hyperplane_sub_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    (a : V) (ha : a ≠ 0) (x xstar : V) (b r : ℝ)
    (hxstar : ⟪a, xstar⟫_ℝ = b + r) :
    ‖x - ((⟪a, x⟫_ℝ - b) / ‖a‖ ^ 2) • a - xstar‖ ^ 2 =
    ‖x - xstar‖ ^ 2 - (⟪a, x - xstar⟫_ℝ) ^ 2 / ‖a‖ ^ 2 + r ^ 2 / ‖a‖ ^ 2 := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hna2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hna
  have inner_aa : ⟪a, a⟫_ℝ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  have h1 : ⟪a, x⟫_ℝ - b = ⟪a, x - xstar⟫_ℝ + r := by
    rw [inner_sub_right, hxstar]; ring
  set e := x - xstar
  set t := ⟪a, e⟫_ℝ
  set N := ‖a‖ ^ 2
  have hN_ne : N ≠ 0 := pow_ne_zero 2 hna
  have key : x - ((⟪a, x⟫_ℝ - b) / N) • a - xstar = e - ((t + r) / N) • a := by
    simp only [e, t, N, h1]; abel
  rw [key]
  have norm_sub : ‖e - ((t + r) / N) • a‖ ^ 2 =
      ‖e‖ ^ 2 - 2 * (((t + r) / N) * t) + ((t + r) / N) ^ 2 * N := by
    have h := norm_sub_sq_real e (((t + r) / N) • a)
    rw [real_inner_smul_right] at h
    have hea : ⟪e, a⟫_ℝ = t := real_inner_comm a e
    rw [hea] at h
    rw [norm_smul, mul_pow] at h
    have hnorm_sq : ‖(t + r) / N‖ ^ 2 = ((t + r) / N) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq] at h
    linarith
  rw [norm_sub]
  field_simp
  ring
