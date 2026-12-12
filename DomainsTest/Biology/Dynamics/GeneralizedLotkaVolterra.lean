/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GeneralizedLotkaVolterra
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of GLV trajectory invariance and permanence -/

namespace DomainsTest.Biology.Dynamics.GeneralizedLotkaVolterra

open Domains.Biology.Dynamics.GeneralizedLotkaVolterra
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)
open Set

private noncomputable def axisTrajectory (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else Real.exp t

private theorem axisTrajectory_integral :
    IsForwardTrajectory (fun _ : Fin 2 => (1 : ℝ)) 0 axisTrajectory := by
  intro t _
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [axisTrajectory, lvField] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · simpa [axisTrajectory, lvField] using (Real.hasDerivAt_exp t).hasDerivWithinAt

example (t : ℝ) (ht : 0 ≤ t) : axisTrajectory t ∈ coordinateFace ({0} : Set (Fin 2)) := by
  have h0 : axisTrajectory 0 ∈ coordinateFace ({0} : Set (Fin 2)) := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [axisTrajectory]
    · intro i hi
      rw [mem_singleton_iff.mp hi]
      simp [axisTrajectory]
  exact mem_coordinateFace ht
    (IsIntegralCurveOn.mono axisTrajectory_integral fun _ h => h.1) h0

-- Backward invariance: a segment that ends in the face `{x₀ = 0}` started in it.
example : axisTrajectory 0 ∈ coordinateFace ({0} : Set (Fin 2)) := by
  have h1 : axisTrajectory 1 ∈ coordinateFace ({0} : Set (Fin 2)) := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [axisTrajectory, Real.exp_nonneg]
    · intro i hi
      rw [mem_singleton_iff.mp hi]
      simp [axisTrajectory]
  exact (mem_coordinateFace_iff zero_le_one
    (IsIntegralCurveOn.mono axisTrajectory_integral fun _ h => h.1)).mpr h1

-- The axis trajectory never enters the open positive orthant, in either time direction.
example (t : ℝ) (ht : 0 ≤ t) :
    axisTrajectory t ∉ positiveOrthant ∧ axisTrajectory 0 ∉ positiveOrthant := by
  have hx : IsTrajectoryOn (fun _ : Fin 2 => (1 : ℝ)) 0 axisTrajectory (Icc 0 t) :=
    IsIntegralCurveOn.mono axisTrajectory_integral fun _ h => h.1
  have h0 : axisTrajectory 0 ∉ positiveOrthant := fun h => by
    simpa [axisTrajectory] using h 0
  exact ⟨fun h => h0 ((mem_positiveOrthant_iff ht hx).mpr h), h0⟩

private theorem constant_zeroField (x₀ : Fin 1 → ℝ) :
    IsForwardTrajectory (0 : Fin 1 → ℝ) 0 (fun _ => x₀) := by
  intro t _
  have hfield : lvField (0 : Fin 1 → ℝ) 0 x₀ = 0 := by
    funext i
    simp [lvField]
  change HasDerivWithinAt (fun _ => x₀) (lvField 0 0 x₀) (Ici 0) t
  rw [hfield]
  exact (hasDerivAt_const t x₀).hasDerivWithinAt

-- Every positive start has a global trajectory, but their sizes have no common upper bound.
example : ¬ IsPermanent (0 : Fin 1 → ℝ) 0 := by
  rintro ⟨_, δ, M, hδ, hδM, hperm⟩
  have hM := hδ.trans_le hδM
  let x₀ : Fin 1 → ℝ := fun _ => M + 1
  have hpos : x₀ ∈ positiveOrthant := fun _ => add_pos hM zero_lt_one
  obtain ⟨T, _, hT⟩ := (hperm x₀ hpos).2.2
  have hbound := hT (fun _ => x₀) (constant_zeroField x₀) rfl T le_rfl (0 : Fin 1)
  exact (not_le_of_gt (lt_add_of_pos_right M zero_lt_one)) hbound.2

end DomainsTest.Biology.Dynamics.GeneralizedLotkaVolterra
