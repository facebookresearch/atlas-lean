/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-! Tests for bounded Lipschitz domains.

* The interval `(-1, 1)`, the unit ball of `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, is a bounded Lipschitz
  domain: at each endpoint `x₀` the unit vector `ν = -x₀` and the constant function `γ = -1` work
  (`isBoundedLipschitzDomain_interval`).
* `ℝ¹` itself is not one, as it is unbounded (`not_isBoundedLipschitzDomain_univ`).
-/

open Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain

@[expose] public section

namespace MathlibExtTest.Analysis.Domain.BoundedLipschitzDomain

local notation "E1" => EuclideanSpace ℝ (Fin 1)

private theorem norm_eq_abs_one (y : E1) : ‖y‖ = |y 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem isBoundedLipschitzDomain_interval :
    IsBoundedLipschitzDomain (Metric.ball (0 : E1) 1) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun x₀ hx₀ => ?_⟩
  rw [frontier_ball (0 : E1) one_ne_zero, mem_sphere_zero_iff_norm] at hx₀
  refine ⟨1, one_pos, -x₀, by rw [norm_neg, hx₀], 0, fun _ => -1, LipschitzWith.const _,
    fun _ _ => rfl, ?_⟩
  have hx0 : |x₀ 0| = 1 := by rw [← norm_eq_abs_one]; exact hx₀
  have hd : ∀ y : E1, dist y x₀ = |y 0 - x₀ 0| := fun y => by
    rw [dist_eq_norm, norm_eq_abs_one]; rfl
  have hi : ∀ y : E1, ⟪y, -x₀⟫ = -(y 0 * x₀ 0) := fun y => by
    simp [PiLp.inner_apply, mul_comm]
  ext y
  simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq, hd, hi,
    norm_eq_abs_one]
  rcases (abs_eq zero_le_one).mp hx0 with h | h <;> rw [h] <;> constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith [(abs_lt.mp h1).2]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp h2).1], by linarith⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith [(abs_lt.mp h1).1]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp h2).2]⟩, h2⟩

theorem not_isBoundedLipschitzDomain_univ : ¬ IsBoundedLipschitzDomain (univ : Set (E1)) :=
  fun h => NormedSpace.unbounded_univ ℝ (E1) h.2.1

end MathlibExtTest.Analysis.Domain.BoundedLipschitzDomain
