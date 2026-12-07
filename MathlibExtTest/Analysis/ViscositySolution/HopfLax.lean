/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ViscositySolution.HopfLax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Topology Set Metric MathlibExt.Analysis.ViscositySolution
open MathlibExt.Analysis.ViscositySolutionWanted

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Dual := Plane →L[ℝ] ℝ

private theorem quadratic_convex : ConvexOn ℝ univ (fun p : Dual => ‖p‖ ^ 2) :=
  (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2

private theorem quadratic_superlinear :
    Tendsto (fun p : Dual => ‖p‖ ^ 2 / ‖p‖) (cocompact Dual) atTop := by
  refine tendsto_norm_cocompact_atTop.congr' ?_
  filter_upwards [(hasBasis_cocompact.mem_iff).2
    ⟨closedBall (0 : Dual) 1, isCompact_closedBall 0 1, subset_refl _⟩] with p hp
  have h : ‖p‖ ≠ 0 := by
    intro hp0
    exact hp (by simp [hp0])
  field_simp [h] <;> ring

private theorem clipped_norm_lipschitz :
    LipschitzWith 1 (fun x : Plane => min ‖x‖ 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, abs_le]
  have hxy := norm_add_le (x - y) y
  rw [sub_add_cancel] at hxy
  have hyx := norm_add_le (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at hyx
  by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
  · rw [min_eq_left hx, min_eq_left hy]
    constructor <;> linarith
  · rw [min_eq_left hx, min_eq_right (le_of_not_ge hy)]
    constructor <;> linarith [norm_nonneg (x - y), lt_of_not_ge hy]
  · rw [min_eq_right (le_of_not_ge hx), min_eq_left hy]
    constructor <;> linarith [norm_nonneg (x - y), lt_of_not_ge hx]
  · rw [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy)]
    constructor <;> linarith [norm_nonneg (x - y)]

-- A quadratic Hamiltonian and a bounded Lipschitz initial function with a cusp at the origin.
example :
    let g : Plane → ℝ := fun x => min ‖x‖ 1
    let L : Plane → ℝ := fun v => ⨆ p : Dual, (p v - ‖p‖ ^ 2)
    let u : Plane × ℝ → ℝ := fun q => ⨅ y : Plane, q.2 * L (q.2⁻¹ • (q.1 - y)) + g y
    IsViscositySolution (fun _ _ p => p (0, 1) + ‖p.comp (ContinuousLinearMap.inl ℝ Plane ℝ)‖ ^ 2)
        (univ ×ˢ Ioi 0) u ∧
      ∀ x : Plane, Tendsto u (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x)) := by
  refine hopfLax_isViscositySolution (fun p : Dual => ‖p‖ ^ 2) quadratic_convex
    quadratic_superlinear (fun x => min ‖x‖ 1) ⟨1, clipped_norm_lipschitz⟩ ⟨1, fun x => ?_⟩
  rw [abs_of_nonneg (le_min (norm_nonneg x) zero_le_one)]
  exact min_le_right _ _

-- The initial trace also holds along the whole space–time filter for constant data.
example (c : ℝ) (x : Plane) :
    let L : Plane → ℝ := fun v => ⨆ p : Dual, (p v - ‖p‖ ^ 2)
    let u : Plane × ℝ → ℝ := fun q => ⨅ y : Plane, q.2 * L (q.2⁻¹ • (q.1 - y)) + c
    Tendsto u (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 c) := by
  have h := hopfLax_isViscositySolution (fun p : Dual => ‖p‖ ^ 2) quadratic_convex
    quadratic_superlinear (fun _ => c) ⟨0, LipschitzWith.const c⟩ ⟨|c|, fun _ => le_rfl⟩
  exact h.2 x

private noncomputable def tracePoint : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

-- The spatial points may vary as the times approach zero from above. The limit at this point
-- is 1, in contrast to the raw zero-time infimum, which is 0.
example (x : ℕ → Plane) (t : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 tracePoint))
    (ht : Tendsto t atTop (𝓝 0)) (htpos : ∀ᶠ n in atTop, 0 < t n) :
    let g : Plane → ℝ := fun y => min ‖y‖ 1
    let L : Plane → ℝ := fun v => ⨆ p : Dual, (p v - ‖p‖ ^ 2)
    let u : Plane × ℝ → ℝ := fun q => ⨅ y : Plane, q.2 * L (q.2⁻¹ • (q.1 - y)) + g y
    Tendsto (fun n => u (x n, t n)) atTop (𝓝 1) ∧ u (tracePoint, 0) = 0 := by
  let g : Plane → ℝ := fun y => min ‖y‖ 1
  let L : Plane → ℝ := fun v => ⨆ p : Dual, (p v - ‖p‖ ^ 2)
  let u : Plane × ℝ → ℝ := fun q => ⨅ y : Plane, q.2 * L (q.2⁻¹ • (q.1 - y)) + g y
  change Tendsto (fun n => u (x n, t n)) atTop (𝓝 1) ∧ u (tracePoint, 0) = 0
  have hg0 (y : Plane) : 0 ≤ g y := le_min (norm_nonneg y) zero_le_one
  have hgb : ∀ y, |g y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hg0 y)]
    exact min_le_right _ _
  have hpoint : g tracePoint = 1 := by simp [g, tracePoint]
  constructor
  · have h := hopfLax_isViscositySolution (fun p : Dual => ‖p‖ ^ 2) quadratic_convex
      quadratic_superlinear g ⟨1, clipped_norm_lipschitz⟩ ⟨1, hgb⟩
    have htrace : Tendsto u (𝓝[univ ×ˢ Ioi 0] (tracePoint, 0)) (𝓝 (g tracePoint)) := h.2 _
    have hpath : Tendsto (fun n => (x n, t n)) atTop
        (𝓝[(univ : Set Plane) ×ˢ Ioi (0 : ℝ)] (tracePoint, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds ht, htpos.mono (fun _ hn => ⟨mem_univ _, hn⟩)⟩
    rw [hpoint] at htrace
    exact htrace.comp hpath
  · have hb : BddBelow (range g) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact hg0 y
    have hz : g 0 = 0 := by simp [g]
    change (⨅ y : Plane, (0 : ℝ) * L ((0 : ℝ)⁻¹ • (tracePoint - y)) + g y) = 0
    simp only [zero_mul, zero_add]
    exact le_antisymm ((ciInf_le hb (0 : Plane)).trans_eq hz) (le_ciInf hg0)
