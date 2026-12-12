/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Module.Convex
public import MathlibExt.Analysis.Convex.FinsetSum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Huber loss with quadratic core and grouped norm regularization -/

@[expose] public section

open Set
open scoped NNReal

namespace Real

/-- For a nonnegative threshold `δ` and real residual `x`, the Huber loss is `x²` when
`|x| ≤ δ`, and `2δ|x| − δ²` otherwise. This uses the squared-error (not half-squared-error)
normalization; at threshold zero the loss vanishes identically.

Sources: Liu, Wu and Zhang, BMC Systems Biology 8 (2014), S1, Eq. (8),
doi:10.1186/1752-0509-8-S3-S1. -/
noncomputable def huberLoss (δ : ℝ≥0) (x : ℝ) : ℝ :=
  if |x| ≤ δ then x ^ 2 else 2 * δ * |x| - δ ^ 2

/-- For every nonnegative threshold and every real residual the Huber loss is nonnegative.

Sources: Derived from Liu, Wu and Zhang (2014), Eq. (8), doi:10.1186/1752-0509-8-S3-S1. -/
theorem huberLoss_nonneg (δ : ℝ≥0) (x : ℝ) : 0 ≤ huberLoss δ x := by
  unfold huberLoss
  split_ifs with h
  · exact sq_nonneg x
  · nlinarith [mul_nonneg δ.coe_nonneg (sub_nonneg.mpr (le_of_not_ge h)), sq_nonneg (δ : ℝ)]

private noncomputable def posSq (x : ℝ) : ℝ := (max x 0) ^ 2

private theorem hasDerivAt_posSq (x : ℝ) : HasDerivAt posSq (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [posSq, max_eq_right hy.le]
  · simp only [max_self, mul_zero]
    have hl : HasDerivWithinAt posSq 0 (Iic 0) 0 := by
      apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ self_mem_Iic
      intro y hy
      simp [posSq, max_eq_right (mem_Iic.mp hy)]
    have hr : HasDerivWithinAt posSq 0 (Ici 0) 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      apply h.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy
      simp [posSq, max_eq_left (mem_Ici.mp hy)]
    simpa using hl.union hr
  · rw [max_eq_left hx.le]
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [posSq, max_eq_left hy.le]

private theorem huberLoss_eq_sub_posSq (δ : ℝ≥0) (x : ℝ) :
    huberLoss δ x = x ^ 2 - posSq (x - δ) - posSq (-x - δ) := by
  have hd := δ.coe_nonneg
  by_cases h : |x| ≤ δ
  · obtain ⟨h₁, h₂⟩ := abs_le.mp h
    simp [huberLoss, h, posSq, max_eq_right (sub_nonpos.mpr h₂),
      max_eq_right (show -x - δ ≤ 0 by linarith)]
  · rcases lt_or_ge x 0 with hx | hx
    · rw [abs_of_neg hx] at h
      simp [huberLoss, abs_of_neg hx, h, posSq, max_eq_right (show x - δ ≤ 0 by linarith),
        max_eq_left (show 0 ≤ -x - δ by linarith)] <;> ring
    · rw [abs_of_nonneg hx] at h
      simp [huberLoss, abs_of_nonneg hx, h, posSq, max_eq_left (show 0 ≤ x - δ by linarith),
        max_eq_right (show -x - δ ≤ 0 by linarith)] <;> ring

/-- For every `δ ≥ 0` the Huber loss has derivative `2 min(max(x, −δ), δ)` at every real `x`,
including the two junctions and the degenerate threshold `δ = 0`.

Sources: Derived from Liu, Wu and Zhang (2014), Eq. (8), doi:10.1186/1752-0509-8-S3-S1. -/
theorem hasDerivAt_huberLoss (δ : ℝ≥0) (x : ℝ) :
    HasDerivAt (huberLoss δ) (2 * min (max x (-(δ : ℝ))) δ) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hp := (hasDerivAt_posSq (x - δ)).comp x ((hasDerivAt_id x).sub_const (δ : ℝ))
  have hn := (hasDerivAt_posSq (-x - δ)).comp x ((hasDerivAt_neg x).sub_const (δ : ℝ))
  rw [show huberLoss δ = _ from funext (huberLoss_eq_sub_posSq δ)]
  refine ((hq.sub hp).sub hn).congr_deriv ?_
  have hd := δ.coe_nonneg
  rcases le_or_gt x (-(δ : ℝ)) with h | h
  · simp [max_eq_right h, min_eq_left (show -(δ : ℝ) ≤ δ by linarith),
      max_eq_right (show x - δ ≤ 0 by linarith), max_eq_left (show 0 ≤ -x - δ by linarith)] <;> ring
  · rw [max_eq_left h.le, max_eq_right (show -x - δ ≤ 0 by linarith)]
    rcases le_or_gt x (δ : ℝ) with h' | h'
    · simp [min_eq_left h', max_eq_right (sub_nonpos.mpr h')]
    · simp [min_eq_right h'.le, max_eq_left (sub_nonneg.mpr h'.le)] <;> ring

/-- For every nonnegative threshold, the derivative of the squared-normalization Huber loss
is globally `2`-Lipschitz on the real line.

Sources: Liu, Wu and Zhang (2014), bound following Eq. (21), doi:10.1186/1752-0509-8-S3-S1;
the Lipschitz estimate is derived here from Eq. (8). -/
theorem lipschitzWith_deriv_huberLoss (δ : ℝ≥0) : LipschitzWith 2 (deriv (huberLoss δ)) := by
  have h := (LipschitzWith.id.max_const (-(δ : ℝ))).min_const (δ : ℝ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [(hasDerivAt_huberLoss δ x).deriv, (hasDerivAt_huberLoss δ y).deriv]
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  simpa using (mul_le_mul_of_nonneg_left (h.dist_le_mul x y) (show (0 : ℝ) ≤ 2 by norm_num))

/-- For every positive threshold, any global Lipschitz constant of the Huber derivative
is at least `2`; together with the upper bound this gives its exact smoothness constant.

Sources: Derived from Liu, Wu and Zhang (2014), Eq. (8), doi:10.1186/1752-0509-8-S3-S1. -/
theorem two_le_of_lipschitzWith_deriv_huberLoss {δ K : ℝ≥0} (hδ : 0 < δ)
    (h : LipschitzWith K (deriv (huberLoss δ))) : 2 ≤ K := by
  have h' := h.dist_le_mul (δ : ℝ) 0
  have hd : 0 < (δ : ℝ) := hδ
  rw [(hasDerivAt_huberLoss δ _).deriv, (hasDerivAt_huberLoss δ _).deriv] at h'
  simp [Real.dist_eq, max_eq_left (show -(δ : ℝ) ≤ δ by linarith),
    max_eq_left (show -(δ : ℝ) ≤ 0 by linarith), min_eq_left hd.le, abs_of_pos hd] at h'
  change (2 : ℝ) ≤ K
  nlinarith [abs_nonneg (2 * (δ : ℝ)), le_abs_self (2 * (δ : ℝ))]

/-- For each nonnegative threshold the Huber loss is continuously differentiable on `ℝ`.

Sources: Derived from Liu, Wu and Zhang (2014), Eq. (8), doi:10.1186/1752-0509-8-S3-S1. -/
theorem contDiff_one_huberLoss (δ : ℝ≥0) : ContDiff ℝ 1 (huberLoss δ) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_huberLoss δ x).differentiableAt,
    (lipschitzWith_deriv_huberLoss δ).continuous⟩

/-- The Huber loss with any nonnegative threshold is convex on the whole real line.

Sources: Liu, Wu and Zhang (2014), Eqs. (8)–(10), doi:10.1186/1752-0509-8-S3-S1;
convexity follows here from the monotonicity of the clipped derivative. -/
theorem convexOn_huberLoss (δ : ℝ≥0) : ConvexOn ℝ univ (huberLoss δ) := by
  apply Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_huberLoss δ x).differentiableAt)
  intro x y hxy
  rw [(hasDerivAt_huberLoss δ x).deriv, (hasDerivAt_huberLoss δ y).deriv]
  gcongr

end Real

/-- On a real module, adding `λ ∑ g, ‖P_g x‖` to a convex real function preserves convexity
on the whole space, for a finite group index, linear maps to a real seminormed space, and
nonnegative `λ`. Neither injectivity nor disjointness of the group maps is required.

Sources: Derived from the group penalty in Liu, Wu and Zhang (2014), Eqs. (7), (10),
doi:10.1186/1752-0509-8-S3-S1. -/
theorem ConvexOn.add_groupNorm {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Fintype G] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (P : G → E →ₗ[ℝ] F) (lam : ℝ≥0) :
    ConvexOn ℝ univ (fun x ↦ f x + lam * ∑ g, ‖P g x‖) := by
  apply hf.add
  apply ConvexOn.smul lam.coe_nonneg
  apply MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ
  intro g _
  exact (convexOn_norm (s := (univ : Set F)) convex_univ).comp_linearMap (P g)
