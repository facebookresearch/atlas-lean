/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the ensemble optimal control model of a multi-clone tumour

Concrete positive and negative examples for every definition of
`Domains.Biology.CancerGenomics.EnsembleOptimalControl`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.EnsembleOptimalControl

namespace DomainsTest.Biology.CancerGenomics.EnsembleOptimalControl

/-- A sensitive clone and a resistant clone with drug-induced switching from the first to the
second. -/
noncomputable def p1 : Params 2 where
  r := ![1, 1 / 2]
  K := 10
  dI := ![1, 0]
  dT := ![1 / 10, 1 / 10]
  A := !![-1 / 100, 1 / 100; 1 / 100, -1 / 100]
  AI := !![-1 / 10, 0; 1 / 10, 0]
  f := ![3 / 4, 1 / 4]
  N₀ := 4

/-- `p1` with an empty tumour. -/
noncomputable def p0 : Params 2 := { p1 with N₀ := 0 }

/-- No growth, turnover or spontaneous switching; only drug-induced switching. -/
noncomputable def p2 : Params 2 where
  r := 0
  K := 10
  dI := 0
  dT := 0
  A := 0
  AI := !![-1, 0; 1, 0]
  f := ![1, 0]
  N₀ := 2

/-! ### Switching matrices and admissible parameters -/

example : IsSwitchingMatrix (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, ?_⟩
  · simp [Fin.forall_fin_two]
  · simp [Fin.forall_fin_two, Fin.sum_univ_two]

example : ¬ IsSwitchingMatrix (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨-, h⟩
  have := h 0
  simp [Fin.sum_univ_two] at this

example : ¬ IsSwitchingMatrix (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨h, -⟩
  have := h 0 1 (by decide)
  norm_num at this

theorem p1_admissible : p1.IsAdmissible 1 20 := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [p1, Fin.forall_fin_two, Fin.sum_univ_two] <;> norm_num

example : ¬ ({ p1 with f := ![1, 1] } : Params 2).IsAdmissible 1 20 := by
  rintro ⟨-, -, -, -, -, -, h, -⟩
  simp [Fin.sum_univ_two] at h

example : ¬ ({ p1 with N₀ := 11 } : Params 2).IsAdmissible 1 20 := by
  rintro ⟨-, -, -, -, -, -, -, -, h⟩
  simp [p1] at h
  norm_num at h

/-! ### Continuous families -/

example : IsContinuousFamily (fun _ : ℝ => p1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact continuous_const

example : ¬ IsContinuousFamily
    (fun θ : ℝ => ({ p1 with K := if θ ≤ 0 then 0 else 1 } : Params 2)) := by
  rintro ⟨-, hK, -⟩
  have hiv := intermediate_value_univ 0 1 hK
  have hmem : (1 / 2 : ℝ) ∈ Icc ((fun θ : ℝ =>
      ({ p1 with K := if θ ≤ 0 then 0 else 1 } : Params 2).K) 0)
      ((fun θ : ℝ => ({ p1 with K := if θ ≤ 0 then 0 else 1 } : Params 2).K) 1) := by
    norm_num
  obtain ⟨θ, hθ⟩ := hiv hmem
  simp only at hθ
  split_ifs at hθ <;> norm_num at hθ

/-! ### The vector field -/

example : total (![1, 2] : Fin 2 → ℝ) = 3 := by
  simp [total, Fin.sum_univ_two]; norm_num

example : total (![1, 2] : Fin 2 → ℝ) ≠ 2 := by
  simp [total, Fin.sum_univ_two]

example : drift p1 ![2, 2] 0 = 1 := by
  simp [drift, total, p1, Fin.sum_univ_two]; norm_num

example : drift p1 ![2, 2] 1 = 2 / 5 := by
  simp [drift, total, p1, Fin.sum_univ_two]; norm_num

example : drift p1 ![2, 2] 0 ≠ 2 := by
  simp [drift, total, p1, Fin.sum_univ_two]; norm_num

example : drift ({ p1 with K := 0 } : Params 2) ![2, 2] 0 = 9 / 5 := by
  simp [drift, total, p1, Fin.sum_univ_two]; norm_num

example : controlField 2 p1 ![2, 2] 0 = -13 / 10 := by
  simp [controlField, total, p1, Fin.sum_univ_two]; norm_num

example : controlField 2 p1 ![2, 2] 1 = 1 / 10 := by
  simp [controlField, total, p1, Fin.sum_univ_two]

example : controlField 2 p1 ![2, 2] 0 ≠ 0 := by
  simp [controlField, total, p1, Fin.sum_univ_two]; norm_num

example : field 2 p1 ![2, 2] 1 0 = -3 / 10 := by
  simp [field, drift, controlField, total, p1, Fin.sum_univ_two]; norm_num

example : field 2 p1 ![2, 2] 0 0 = drift p1 ![2, 2] 0 := by
  simp [field]

example : field 2 p1 ![2, 2] 1 0 ≠ drift p1 ![2, 2] 0 := by
  simp [field, drift, controlField, total, p1, Fin.sum_univ_two]; norm_num

example : field 2 p1 ![2, 2] 1 0 = -3 / 10 := by
  rw [field_apply]
  simp [total, p1, Fin.sum_univ_two]; norm_num

example : total (field 2 p1 ![2, 2] 1) = 1 / 5 := by
  rw [total_field p1_admissible.2.2.2.1.2 p1_admissible.2.2.2.2.1.2]
  simp [total, p1, Fin.sum_univ_two]; norm_num

/-! ### Initial states and the state set -/

example : initialState p1 = ![3, 1] := by
  ext i; fin_cases i <;> simp [initialState, p1]

example : initialState p1 ≠ ![4, 0] := by
  intro h
  have := congrFun h 1
  simp [initialState, p1] at this

example : (![3, 1] : Fin 2 → ℝ) ∈ stateSet p1 := by
  refine ⟨?_, ?_⟩
  · simp [Fin.forall_fin_two]
  · simp [total, p1, Fin.sum_univ_two]; norm_num

example : (![-1, 1] : Fin 2 → ℝ) ∉ stateSet p1 := by
  rintro ⟨h, -⟩
  have := h 0
  norm_num at this

example : (![6, 6] : Fin 2 → ℝ) ∉ stateSet p1 := by
  rintro ⟨-, h⟩
  simp [total, p1, Fin.sum_univ_two] at h
  norm_num at h

example : initialState p1 ∈ stateSet p1 := initialState_mem_stateSet p1_admissible

/-! ### Admissible doses and the sign cone -/

private theorem neBot_ae : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot :=
  ae_neBot.mpr (by simp [Measure.restrict_eq_zero])

example : (fun _ : ℝ => (1 : ℝ)) ∈ admissibleDoses 1 2 :=
  ⟨memLp_const 1, ae_of_all _ fun _ => by norm_num⟩

example : (fun _ : ℝ => (3 : ℝ)) ∉ admissibleDoses 1 2 := by
  rintro ⟨-, h⟩
  have := neBot_ae
  have := (eventually_const (f := ae (volume.restrict (Icc (0 : ℝ) 1)))).mp h
  norm_num at this

example : (fun _ : ℝ => (0 : ℝ)) ∈ signCone 1 2 (fun _ => 0) :=
  ⟨memLp_const 0, ae_of_all _ fun _ => by norm_num⟩

example : (fun _ : ℝ => (-1 : ℝ)) ∉ signCone 1 2 (fun _ => 0) := by
  rintro ⟨-, h⟩
  have := neBot_ae
  have := (eventually_const (f := ae (volume.restrict (Icc (0 : ℝ) 1)))).mp h
  norm_num at this

example : (fun _ : ℝ => (1 : ℝ)) ∈ signCone 1 2 (fun _ => 1) :=
  ⟨memLp_const 1, ae_of_all _ fun _ => by norm_num⟩

example : (fun _ : ℝ => (1 : ℝ)) ∉ signCone 1 2 (fun _ => 2) := by
  rintro ⟨-, h⟩
  have := neBot_ae
  have := (eventually_const (f := ae (volume.restrict (Icc (0 : ℝ) 1)))).mp h
  norm_num at this

/-! ### Solutions and trajectories -/

private theorem field_p0_zero (d : ℝ) : field 1 p0 0 d = 0 := by
  ext i
  simp [field, drift, controlField, total]

private theorem field_p2_zero_dose (x : Fin 2 → ℝ) : field 1 p2 x 0 = 0 := by
  ext i
  simp [field, drift, p2]

example : IsSolution 1 p0 1 (fun _ => 1) 0 (fun _ => 0) := by
  intro i
  refine ⟨by simp [field_p0_zero], fun t _ => ?_⟩
  simp [field_p0_zero]

example : ¬ IsSolution 1 p0 1 (fun _ => 1) 0 (fun _ => ![1, 0]) := by
  intro h
  have := (h 0).2 0 ⟨le_rfl, zero_le_one⟩
  simp at this

theorem p2_isSolution : IsSolution 1 p2 1 (fun _ => 0) (initialState p2) fun _ => ![2, 0] := by
  intro i
  refine ⟨by simp [field_p2_zero_dose], fun t _ => ?_⟩
  simp only [field_p2_zero_dose, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
  fin_cases i <;> simp [initialState, p2]

theorem trajectory_p2 : ∀ t ∈ Icc (0 : ℝ) 1,
    trajectory 1 p2 1 (fun _ => 0) t = ![2, 0] := by
  intro t ht
  have hs : IsSolution 1 p2 1 (fun _ => 0) (initialState p2) (trajectory 1 p2 1 fun _ => 0) :=
    Classical.epsilon_spec ⟨_, p2_isSolution⟩
  ext i
  rw [(hs i).2 t ht]
  simp only [field_p2_zero_dose, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
  fin_cases i <;> simp [initialState, p2]

example : trajectory 1 p2 1 (fun _ => 0) 0 ≠ 0 := by
  rw [trajectory_p2 0 ⟨le_rfl, zero_le_one⟩]
  intro h
  have := congrFun h 0
  simp at this

/-- The invariance lemma keeps the trajectory of the empty tumour in the state set. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, trajectory 1 p0 1 (fun _ => 1) t ∈ stateSet p0 := by
  have hadm : p0.IsAdmissible 1 20 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := p1_admissible
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp [p0, p1]⟩
  have hex : ∃ X, IsSolution 1 p0 1 (fun _ => 1) (initialState p0) X := by
    refine ⟨fun _ => 0, fun i => ⟨by simp [field_p0_zero], fun t _ => ?_⟩⟩
    simp only [field_p0_zero, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
    simp [initialState, p0]
  exact (trajectory_mem_stateSet (by simp [p0, p1]) hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
    (ae_of_all _ fun _ => by norm_num) (initialState_mem_stateSet hadm) hex).2

/-! ### Ensemble cost, adjoints and switching function -/

example : ensembleCost (Measure.dirac ()) (fun _ => p2) 1 1 id (fun _ => 0) = 2 := by
  rw [ensembleCost, integral_dirac]
  rw [intervalIntegral.integral_congr (g := fun _ => (2 : ℝ)) fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simp [trajectory_p2 t ht, total, Fin.sum_univ_two]]
  simp

example : ensembleCost (Measure.dirac ()) (fun _ => p2) 1 1 id (fun _ => 0) ≠ 0 := by
  rw [ensembleCost, integral_dirac]
  rw [intervalIntegral.integral_congr (g := fun _ => (2 : ℝ)) fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simp [trajectory_p2 t ht, total, Fin.sum_univ_two]]
  simp

example : adjointRHS 1 p1 (fun _ => 5) ![2, 2] 1 0 = 0 := by
  ext j
  simp [adjointRHS]

example : adjointRHS 1 p1 id ![2, 2] 1 0 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [adjointRHS] at this

/-- At the full dose, the field of `p2` is the linear map `y ↦ Aᴵ y`. -/
private theorem field_p2_one :
    (fun y => field 1 p2 y 1) = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' p2.AI)) := by
  funext y
  ext i
  fin_cases i <;>
    simp [field, drift, controlField, p2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Jacobian term is `g ∂ₓF`, that is `(gᵀ Aᴵ)ⱼ = ∑ᵢ gᵢ Aᴵᵢⱼ` for `p2`. -/
example : adjointRHS 1 p2 (fun _ => 0) ![1, 1] 1 ![1, 0] = ![-1, 0] := by
  ext j
  simp only [adjointRHS, field_p2_one, ContinuousLinearMap.fderiv, deriv_const']
  fin_cases j <;>
    simp [p2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]

/-- The transposed Jacobian `∂ₓF g`, here `Aᴵ g = (-1, 1)`, is not the adjoint right-hand side. -/
example : adjointRHS 1 p2 (fun _ => 0) ![1, 1] 1 ![1, 0] ≠ ![-1, 1] := by
  intro h
  have := congrFun h 1
  simp only [adjointRHS, field_p2_one, ContinuousLinearMap.fderiv, deriv_const'] at this
  simp [p2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] at this

example : IsAdjoint 1 p1 1 (fun _ => 5) (fun _ => 1) (fun _ => ![2, 2]) (fun _ => 0) := by
  intro j
  refine ⟨by simp [adjointRHS], fun t _ => ?_⟩
  simp [adjointRHS]

example : ¬ IsAdjoint 1 p1 1 id (fun _ => 1) (fun _ => ![2, 2]) (fun _ => 0) := by
  intro h
  have := (h 0).2 0 ⟨le_rfl, zero_le_one⟩
  simp [adjointRHS] at this

example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    switchingFunction (Measure.dirac ()) (fun _ => p2) 1 1 (fun _ => 0)
      (fun _ _ => ![1, 0]) t = -2 := by
  rw [switchingFunction, integral_dirac, trajectory_p2 t ht]
  simp [controlField, total, p2, Fin.sum_univ_two]

example (t : ℝ) :
    switchingFunction (Measure.dirac ()) (fun _ => p2) 1 1 (fun _ => 0) (fun _ _ => 0) t = 0 := by
  simp [switchingFunction]

example : switchingFunction (Measure.dirac ()) (fun _ => p2) 1 1 (fun _ => 0)
    (fun _ _ => ![1, 0]) 0 ≠ 0 := by
  rw [switchingFunction, integral_dirac, trajectory_p2 0 ⟨le_rfl, zero_le_one⟩]
  simp [controlField, total, p2, Fin.sum_univ_two]

/-! ### Weak convergence -/

example : WeakL2Tendsto 1 (fun _ => fun _ => (1 : ℝ)) (fun _ => 1) :=
  ⟨memLp_const 1, fun _ _ => tendsto_const_nhds⟩

example : ¬ WeakL2Tendsto 1 (fun _ => fun _ => (1 : ℝ)) (fun _ => 0) := by
  rintro ⟨-, h⟩
  have := tendsto_nhds_unique (h (fun _ => 1) (memLp_const 1)) tendsto_const_nhds
  simp at this

/-! ### Projections and the projected gradient step -/

example : clip 2 3 = 2 := by norm_num [clip]
example : clip 2 (-1) = 0 := by norm_num [clip]
example : clip 2 1 = 1 := by norm_num [clip]
example : clip 2 3 ≠ 3 := by norm_num [clip]

example : tangentProj 2 0 (-1) = 0 := by norm_num [tangentProj]
example : tangentProj 2 0 1 = 1 := by norm_num [tangentProj]
example : tangentProj 2 2 1 = 0 := by norm_num [tangentProj]
example : tangentProj 2 2 (-1) = -1 := by norm_num [tangentProj]
example : tangentProj 2 1 (-1) = -1 := by norm_num [tangentProj]
example : tangentProj 2 3 1 = 0 := by norm_num [tangentProj]
example : tangentProj 2 0 (-1) ≠ -1 := by norm_num [tangentProj]

example : projDoses 2 (fun t => t) 3 = 2 := by norm_num [projDoses, clip]
example : projDoses 2 (fun t => t) 3 ≠ 3 := by norm_num [projDoses, clip]
example : projTangent 2 (fun _ => 0) (fun t => t) (-1) = 0 := by
  norm_num [projTangent, tangentProj]
example : projTangent 2 (fun _ => 1) (fun t => t) (-1) = -1 := by
  norm_num [projTangent, tangentProj]
example : projTangent 2 (fun _ => 2) (fun t => t) 1 ≠ 1 := by
  norm_num [projTangent, tangentProj]

/-- Proposition 2.8 at the lower bound: a step that would make the dose negative is cut. -/
example : clip 2 (0 - 1 * 3) = clip 2 (0 + 1 * tangentProj 2 0 (-3)) :=
  clip_sub_eq ⟨le_rfl, by norm_num⟩ one_pos

example : clip 2 (0 - 1 * 3) = 0 := by norm_num [clip]

/-! ### Minimum condition -/

example : (0 < (1 : ℝ) → (0 : ℝ) = 0) ∧ ((1 : ℝ) < 0 → (0 : ℝ) = 2) :=
  bangBang_of_minimum (Dmax := 2) ⟨le_rfl, by norm_num⟩ fun v hv => by nlinarith [hv.1]

example : ¬ ∀ v ∈ Icc (0 : ℝ) 2, (1 : ℝ) * 1 ≤ 1 * v := by
  intro h
  have := h 0 ⟨le_rfl, by norm_num⟩
  norm_num at this

end DomainsTest.Biology.CancerGenomics.EnsembleOptimalControl
