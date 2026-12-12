/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.MetastableInternalStates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for metastability with fast internal states
-/

namespace DomainsTest.Biology.SystemsBiology.MetastableInternalStates

open Domains.Biology.SystemsBiology.MetastableInternalStates
open MathlibExt.Biology.Dynamics.SystemsBiology Matrix

/-- A two-state model with symmetric unit jump rates and the bistable drift `x - x³`. -/
private noncomputable def twoStateModel : Model 2 where
  A := fun _ => !![-1, 1; 1, -1]
  v := fun _ x => x - x ^ 3
  b := fun _ _ => 1
  ρ := fun _ _ => 1 / 2
  κ := 1 / 2
  xm := -1
  xs := 0
  xp := 1

private theorem twoStateModel_avgDrift (x : ℝ) : twoStateModel.avgDrift x = x - x ^ 3 := by
  simp [Model.avgDrift, twoStateModel]

private theorem twoStateModel_deriv_avgDrift (x : ℝ) :
    deriv twoStateModel.avgDrift x = 1 - 3 * x ^ 2 := by
  have hfun : twoStateModel.avgDrift = id - fun y : ℝ => y ^ 3 := by
    funext y
    simpa [Pi.sub_apply, id_eq] using twoStateModel_avgDrift y
  rw [hfun, ((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).deriv]
  ring

private theorem twoStateModel_valid : twoStateModel.Valid := by
  refine
    { states := by norm_num
      rate := ?_
      irreducible := ?_
      quasi_pos := by intros; norm_num [twoStateModel]
      quasi_sum := by intros; norm_num [twoStateModel, Fin.sum_univ_two]
      quasi_null := ?_
      diffusion := by intros; norm_num [twoStateModel]
      scales := by norm_num [twoStateModel]
      order := by norm_num [twoStateModel]
      signs := ?_
      fixed := by norm_num [Model.avgDrift, twoStateModel, Fin.sum_univ_two]
      stable := by
        change deriv twoStateModel.avgDrift (-1) < 0 ∧ 0 < deriv twoStateModel.avgDrift 0 ∧
          deriv twoStateModel.avgDrift 1 < 0
        rw [twoStateModel_deriv_avgDrift (-1), twoStateModel_deriv_avgDrift 0,
          twoStateModel_deriv_avgDrift 1]
        norm_num
      regularity := ?_ }
  · intro x
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [twoStateModel]
    · intro i
      fin_cases i <;> norm_num [twoStateModel, Fin.sum_univ_two]
  · intro x i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single ⟨by decide, by norm_num [twoStateModel]⟩
    · exact .single ⟨by decide, by norm_num [twoStateModel]⟩
    · exact .refl
  · intro x i
    fin_cases i <;> norm_num [twoStateModel, Fin.sum_univ_two]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : x < -1 := by simpa [twoStateModel] using hx
      rw [twoStateModel_avgDrift]
      have hx0 : x < 0 := by linarith
      have hleft : 0 < 1 - x := by linarith
      have hright : 1 + x < 0 := by linarith
      calc
        x - x ^ 3 = x * (1 - x) * (1 + x) := by ring
        _ > 0 := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hx0 hleft) hright
    · intro x hx
      have hx' : x ∈ Set.Ioo (-1) 0 := by simpa [twoStateModel] using hx
      rw [twoStateModel_avgDrift]
      have hx0 : x < 0 := hx'.2
      have hleft : 0 < 1 - x := by linarith
      have hright : 0 < 1 + x := by linarith [hx'.1]
      calc
        x - x ^ 3 = x * (1 - x) * (1 + x) := by ring
        _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx0 hleft) hright
    · intro x hx
      have hx' : x ∈ Set.Ioo 0 1 := by simpa [twoStateModel] using hx
      rw [twoStateModel_avgDrift]
      have hx0 : 0 < x := hx'.1
      have hleft : 0 < 1 - x := by linarith [hx'.2]
      have hright : 0 < 1 + x := by linarith
      calc
        x - x ^ 3 = x * (1 - x) * (1 + x) := by ring
        _ > 0 := mul_pos (mul_pos hx0 hleft) hright
    · intro x hx
      have hx' : 1 < x := by simpa [twoStateModel] using hx
      rw [twoStateModel_avgDrift]
      have hx0 : 0 < x := by linarith
      have hleft : 1 - x < 0 := by linarith
      have hright : 0 < 1 + x := by linarith
      calc
        x - x ^ 3 = x * (1 - x) * (1 + x) := by ring
        _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx0 hleft) hright
  · refine ⟨?_, ?_, ?_⟩
    · intro s
      simp only [twoStateModel]
      fun_prop
    · intro s
      simp only [twoStateModel]
      have hid : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
      exact hid.sub (hid.pow 3)
    · intro i j
      simp only [twoStateModel]
      fun_prop

/-- The concrete valid model exercises all conclusions of the boundary-layer theorem. -/
example :
    (∃ ζ : Fin 2 → ℝ, twoStateModel.IsBoundaryLayerVector ζ) ∧
      (∀ ζ ξ : Fin 2 → ℝ, twoStateModel.IsBoundaryLayerVector ζ →
        twoStateModel.IsBoundaryLayerVector ξ → ∃ c : ℝ, ∀ s : Fin 2, ξ s = ζ s + c) ∧
      ∀ ζ ξ : Fin 2 → ℝ, twoStateModel.IsBoundaryLayerVector ζ →
        twoStateModel.IsBoundaryLayerVector ξ → twoStateModel.bConst ζ = twoStateModel.bConst ξ :=
  twoStateModel.boundary_layer_vector_exists_and_constant_well_defined twoStateModel_valid

end DomainsTest.Biology.SystemsBiology.MetastableInternalStates
