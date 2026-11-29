/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.LocallyConvex.ProjectiveTensorProduct.Evaluation
public import Mathlib.Tactic.NormNum

/-!
# Real evaluation of projective tensors

The factors retain their usual real topology. The tensor uniformity and completed
additive and scalar structures are those supplied by the projective tensor API.
We check signed evaluation, nonvanishing after completion and an actual projective
seminorm bound. The zero functional acts as zero on every completion point.
-/

@[expose] public section

open scoped TensorProduct

namespace MathlibExtTest.ProjectiveTensorProduct

open TensorProduct.Projective

noncomputable section

local instance : UniformSpace (ℝ ⊗[ℝ] ℝ) := uniformSpace ℝ ℝ ℝ
local instance : AddCommGroup (Completion ℝ ℝ ℝ) := completionAddCommGroup ℝ ℝ ℝ
local instance : Module ℝ (Completion ℝ ℝ ℝ) := completionModule ℝ ℝ ℝ

private theorem identityCompletedTmul (x y : ℝ) :
    evalLeftCompletion (F := ℝ) (ContinuousLinearMap.id ℝ ℝ)
      ((x ⊗ₜ[ℝ] y : ℝ ⊗[ℝ] ℝ) : Completion ℝ ℝ ℝ) = x * y := by
  simpa only [ContinuousLinearMap.id_apply, smul_eq_mul] using
    evalLeftCompletion_tmul (ContinuousLinearMap.id ℝ ℝ) x y

example :
    evalLeftCompletion (F := ℝ) (ContinuousLinearMap.id ℝ ℝ)
      ((((2 : ℝ) ⊗ₜ[ℝ] (3 : ℝ) : ℝ ⊗[ℝ] ℝ) : Completion ℝ ℝ ℝ) +
        (((4 : ℝ) ⊗ₜ[ℝ] (-2 : ℝ) : ℝ ⊗[ℝ] ℝ) : Completion ℝ ℝ ℝ)) = -2 := by
  simp only [map_add, identityCompletedTmul]
  norm_num

example :
    (((2 : ℝ) ⊗ₜ[ℝ] (3 : ℝ) : ℝ ⊗[ℝ] ℝ) : Completion ℝ ℝ ℝ) ≠ 0 := by
  intro hz
  have hvalue := identityCompletedTmul 2 3
  rw [hz, map_zero] at hvalue
  norm_num at hvalue

private def normPair : SeminormPairs ℝ ℝ ℝ :=
  (⟨normSeminorm ℝ ℝ, continuous_norm⟩, ⟨normSeminorm ℝ ℝ, continuous_norm⟩)

example : (6 : ℝ) ≤ family ℝ ℝ ℝ normPair ((2 : ℝ) ⊗ₜ[ℝ] (3 : ℝ)) := by
  change (6 : ℝ) ≤ seminorm ℝ ℝ ℝ (normSeminorm ℝ ℝ) (normSeminorm ℝ ℝ)
    ((2 : ℝ) ⊗ₜ[ℝ] (3 : ℝ))
  have h := evalLeft_projectiveBound (ContinuousLinearMap.id ℝ ℝ)
    (normSeminorm ℝ ℝ) ((2 : ℝ) ⊗ₜ[ℝ] (3 : ℝ))
  simp only [ContinuousLinearMap.coe_id, Seminorm.comp_id, evalLeftLinear_tmul,
    LinearMap.id_apply, smul_eq_mul, coe_normSeminorm] at h
  norm_num [Real.norm_eq_abs] at h
  exact h

example (z : Completion ℝ ℝ ℝ) :
    evalLeftCompletion (F := ℝ) (0 : ℝ →L[ℝ] ℝ) z = 0 := by
  refine UniformSpace.Completion.induction_on z ?_ ?_
  · exact isClosed_eq
      (evalLeftCompletion (F := ℝ) (0 : ℝ →L[ℝ] ℝ)).continuous continuous_const
  · intro t
    rw [evalLeftCompletion_coe]
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
        rw [evalLeft_tmul]
        simp only [zero_apply, zero_smul]
    | add a b ha hb =>
        rw [map_add, ha, hb, zero_add]

end

end MathlibExtTest.ProjectiveTensorProduct
