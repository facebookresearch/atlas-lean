/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SwellingMediumPacking
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tests for the packing equilibrium of a swelling medium

Witnesses for the declarations of `Domains.Biology.Biophysics.SwellingMediumPacking` on the line
(`d = 1`) with the potential `W x = ‖x‖²`, the local particle volume `τ = 1` and `N = 1`:

* the assumptions hold (a smooth confining potential, compact spheres as level sets with positive
  `0`-dimensional measure, the origin as the only critical point, and a packing density holding
  more than `N` particles), so that the hypotheses of the statements are satisfiable.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open Domains.Biology.Biophysics.SwellingMediumPacking

namespace DomainsTest.Biology.Biophysics.SwellingMediumPacking

/-- The assumptions hold for the potential `‖x‖²` and the unit particle volume on the line. -/
example : Assumptions (fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖ ^ 2) (fun _ => (1 : ℝ)) 1 where
  W_smooth := contDiff_norm_sq ℝ
  τ_inv_smooth := contDiff_const
  W_nonneg x := by positivity
  τ_pos _ := one_pos
  level_sets u hu := by
    have hset : {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ^ 2 = u} = Metric.sphere 0 (Real.sqrt u) := by
      ext x
      simp only [mem_ofPred_eq, mem_sphere_iff_norm, sub_zero]
      constructor
      · intro h
        rw [← h, Real.sqrt_sq (norm_nonneg x)]
      · intro h
        rw [h, Real.sq_sqrt hu.le]
    rw [hset]
    refine ⟨isCompact_sphere _ _, ?_⟩
    have hp : EuclideanSpace.single (0 : Fin 1) (Real.sqrt u) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) (Real.sqrt u) := by
      simp [abs_of_nonneg (Real.sqrt_nonneg u)]
    have h0 : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
    rw [h0]
    calc (0 : ℝ≥0∞) < μH[0] ({EuclideanSpace.single (0 : Fin 1) (Real.sqrt u)} : Set _) := by
          rw [Measure.hausdorffMeasure_zero_singleton]; exact one_pos
      _ ≤ _ := measure_mono (singleton_subset_iff.2 hp)
  critical x hx := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv
    rw [hx] at h
    have := congrArg (fun L => L x) h
    simp at this
    exact this
  W_zero := by simp
  coercive := (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  N_pos := one_pos
  room := by
    simp only [inv_one, ENNReal.ofReal_one, lintegral_const, one_mul]
    rw [measure_univ_of_isAddLeftInvariant]
    exact ENNReal.one_lt_top

end DomainsTest.Biology.Biophysics.SwellingMediumPacking
