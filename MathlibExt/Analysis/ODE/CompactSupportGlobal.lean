/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# Complete trajectories for compactly supported vector fields

A bounded Lipschitz field satisfies the Picard–Lindelöf estimates on arbitrarily long time
intervals. Uniqueness makes the resulting solutions agree on their overlaps.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology NNReal

namespace ODE

/-- In a complete real normed space, for any continuously differentiable compactly supported
vector field `f` and any initial point `x`, a trajectory through `x` at zero solves `z′ = f(z)`
at every real time.
Sources: J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.16;
Banach-space version derived here by Picard–Lindelöf and uniqueness. -/
theorem exists_global_of_compactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : E) :
    ∃ z : ℝ → E, z 0 = x ∧ ∀ t, HasDerivAt z (f (z t)) t := by
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨K, hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv one_ne_zero)
  let K' := Real.toNNReal K
  let L' := Real.toNNReal L
  have lip : LipschitzWith K' f := lipschitzWith_of_nnNorm_fderiv_le hd.differentiable_one
    (fun y ↦ by change ‖fderiv ℝ f y‖ ≤ (K' : ℝ); exact (hK y).trans (Real.le_coe_toNNReal _))
  have localSol (a : ℝ) (ha : 0 < a) : ∃ z : ℝ → E, z 0 = x ∧
      ∀ t ∈ Ioo (-a) a, HasDerivAt z (f (z t)) t := by
    let t₀ : Icc (-a) a := ⟨0, by constructor <;> linarith⟩
    let A : ℝ≥0 := L' * Real.toNNReal a
    have pic : IsPicardLindelof (fun _ y ↦ f y) t₀ x A 0 L' K' := {
      lipschitzOnWith := fun _ _ ↦ lip.lipschitzOnWith
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ y _ ↦ (hL y).trans (Real.le_coe_toNNReal _)
      mul_max_le := by simp [t₀, A, Real.toNNReal_of_nonneg ha.le] }
    obtain ⟨z, hz, h⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨z, hz, fun t ht ↦ (h t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  let R (s : ℝ) := |s| + 1
  have hR (s : ℝ) : 0 < R s := by dsimp [R]; positivity
  choose z h₀ hz using fun s ↦ localSol (R s) (hR s)
  have overlap (a b t : ℝ) (ha : |t| < R a) (hb : |t| < R b) : z a t = z b t := by
    let c := min (R a) (R b)
    have hc' : 0 < c := lt_min (hR _) (hR _)
    have restrict (u : ℝ) (hu : c ≤ R u) (s : ℝ) (hs : s ∈ Ioo (-c) c) :
        HasDerivAt (z u) (f (z u s)) s ∧ z u s ∈ (univ : Set E) :=
      ⟨hz u _ ⟨lt_of_le_of_lt (neg_le_neg hu) hs.1, hs.2.trans_le hu⟩, mem_univ _⟩
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ f) (s := fun _ ↦ univ)
      (fun _ _ ↦ lip.lipschitzOnWith) (show (0 : ℝ) ∈ Ioo (-c) c from ⟨by linarith, hc'⟩)
      (restrict a (min_le_left _ _)) (restrict b (min_le_right _ _))
      ((h₀ a).trans (h₀ b).symm) ((abs_lt.mp (lt_min ha hb)) : t ∈ Ioo (-c) c)
  refine ⟨fun t ↦ z t t, h₀ 0, fun t ↦ ?_⟩
  have ht : |t| < R t := by dsimp [R]; linarith
  apply (hz t t (abs_lt.mp ht)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with s hs
  exact overlap s t s (by dsimp [R]; linarith) (abs_lt.mpr hs)

end ODE
