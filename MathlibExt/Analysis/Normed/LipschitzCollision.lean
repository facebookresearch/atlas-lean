/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Collisions under Lipschitz perturbations with pointwise budgets

Besides the direct Lipschitz bound on a difference, two auxiliary points give another
bound: travel from each endpoint to its auxiliary point and pay the norm budget there.
These bounds describe exactly the possible differences, even for maps into an arbitrary
real normed space. To realize a difference it suffices to work on the line it spans.
-/

public section

namespace MathlibExt.Analysis.Normed

open scoped NNReal

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scalar_difference (K : ℝ≥0) (r : X → ℝ) (hr : ∀ t, 0 ≤ r t)
    (x y : X) (d : ℝ) (hd : 0 ≤ d) (hxy : d ≤ K * dist x y)
    (h : ∀ u v, d ≤ r u + K * dist x u + (r v + K * dist y v)) :
    ∃ p : X → ℝ, LipschitzWith K p ∧ (∀ t, |p t| ≤ r t) ∧ p x - p y = d := by
  have : Nonempty X := ⟨x⟩
  let c (t : X) := r t + K * dist x t
  have hc (t : X) : 0 ≤ c t := add_nonneg (hr t) (mul_nonneg K.coe_nonneg dist_nonneg)
  let a := min d (⨅ t, c t)
  let b := d - a
  have ha : 0 ≤ a := le_min hd (le_ciInf hc)
  have hb : 0 ≤ b := sub_nonneg.mpr (min_le_left _ _)
  have hsum : a + b = d := add_sub_cancel _ _
  have hleft (t : X) : a ≤ r t + K * dist x t := by
    have bounded : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨u, rfl⟩; exact hc u⟩
    exact (min_le_right _ _).trans (ciInf_le bounded t)
  have hright (t : X) : b ≤ r t + K * dist y t := by
    have ht : 0 ≤ r t + K * dist y t := add_nonneg (hr t) (mul_nonneg K.coe_nonneg dist_nonneg)
    have hlow : d - (r t + K * dist y t) ≤ a := by
      refine le_min (sub_le_self _ ht) (le_ciInf fun u => ?_)
      exact sub_le_iff_le_add.mpr (h u t)
    linarith
  let lo (t : X) := a - K * dist x t
  let hi (t : X) := K * dist y t - b
  have hlo : LipschitzWith K lo := by
    apply LipschitzWith.of_le_add_mul
    intro u v
    unfold lo
    linarith only [mul_le_mul_of_nonneg_left (dist_triangle x u v) K.coe_nonneg]
  have hhi : LipschitzWith K hi := by
    apply LipschitzWith.of_le_add_mul
    intro u v
    unfold hi
    rw [dist_comm u v]
    linarith only [mul_le_mul_of_nonneg_left (dist_triangle y v u) K.coe_nonneg]
  -- Clip zero between the two cones. At each endpoint the cones force the desired value.
  refine ⟨fun t => max (lo t) (min 0 (hi t)), ?_, ?_, ?_⟩
  · simpa using hlo.max ((LipschitzWith.const (α := X) (0 : ℝ)).min hhi)
  · intro t
    apply abs_le.mpr
    unfold lo hi
    exact ⟨le_max_of_le_right (le_min (neg_nonpos.mpr (hr t)) (by linarith [hright t])),
      max_le (by linarith [hleft t]) ((min_le_left _ _).trans (hr t))⟩
  · have hx : lo x = a := by simp [lo]
    have hy : hi y = -b := by simp [hi]
    have hly : lo y ≤ -b := by unfold lo; linarith
    change max (lo x) (min 0 (hi x)) - max (lo y) (min 0 (hi y)) = d
    rw [hx, max_eq_left ((min_le_left _ _).trans ha), hy, min_eq_right (neg_nonpos.mpr hb),
      max_eq_right hly, sub_neg_eq_add, hsum]

/-- On a pseudometric space, a vector `z` in a real normed space is the difference
`g x - g y` of a `K`-Lipschitz map satisfying nonnegative pointwise norm budgets `r` if
and only if its norm is bounded by the direct Lipschitz cost and by the combined costs of
reaching any two auxiliary points and paying their respective budgets. -/
theorem exists_budgeted_difference_iff (K : ℝ≥0) (r : X → ℝ) (hr : ∀ t, 0 ≤ r t)
    (x y : X) (z : E) :
    (∃ g : X → E, LipschitzWith K g ∧ (∀ t, ‖g t‖ ≤ r t) ∧ g x - g y = z) ↔
      ‖z‖ ≤ K * dist x y ∧
        ∀ u v, ‖z‖ ≤ r u + K * dist x u + (r v + K * dist y v) := by
  constructor
  · rintro ⟨g, hg, hgr, rfl⟩
    have bound (u v : X) : ‖g u - g v‖ ≤ K * dist u v := by
      rw [← dist_eq_norm]
      exact hg.dist_le_mul u v
    have atPoint (u v : X) : ‖g u‖ ≤ r v + K * dist u v := by
      linarith only [norm_sub_norm_le (g u) (g v), bound u v, hgr v]
    exact ⟨bound x y, fun u v => (norm_sub_le _ _).trans (add_le_add (atPoint x u) (atPoint y v))⟩
  · rintro ⟨hxy, h⟩
    by_cases hz : z = 0
    · exact ⟨fun _ => 0, (LipschitzWith.const _).weaken zero_le,
        fun t => by simpa using hr t, by simp [hz]⟩
    obtain ⟨p, hp, hpr, hdiff⟩ := scalar_difference K r hr x y ‖z‖ (norm_nonneg _) hxy h
    let e := ‖z‖⁻¹ • z
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have he : ‖e‖ = 1 := by
      rw [show e = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
    refine ⟨fun t => p t • e, LipschitzWith.of_dist_le_mul fun u v => ?_, fun t => ?_, ?_⟩
    · rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, ← dist_eq_norm]
      exact hp.dist_le_mul u v
    · rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hpr t
    · rw [← sub_smul, hdiff]
      unfold e
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- An arbitrary map `f` from a pseudometric space to a real normed space can be made to
agree at `x` and `y` by adding a `K`-Lipschitz perturbation with nonnegative norm budgets
`r` exactly when the original separation meets the direct bound and every two-point
budget bound. Equality in these bounds is allowed. -/
theorem exists_lipschitz_collision_iff (K : ℝ≥0) (r : X → ℝ) (hr : ∀ t, 0 ≤ r t)
    (f : X → E) (x y : X) :
    (∃ g : X → E, LipschitzWith K g ∧ (∀ t, ‖g t‖ ≤ r t) ∧ f x + g x = f y + g y) ↔
      dist (f x) (f y) ≤ K * dist x y ∧
        ∀ u v, dist (f x) (f y) ≤ r u + K * dist x u + (r v + K * dist y v) := by
  rw [dist_comm (f x), dist_eq_norm, ← exists_budgeted_difference_iff K r hr x y (f y - f x)]
  simp only [sub_eq_sub_iff_add_eq_add, add_comm (f x)]

end MathlibExt.Analysis.Normed
