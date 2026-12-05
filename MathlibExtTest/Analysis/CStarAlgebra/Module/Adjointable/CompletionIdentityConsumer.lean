/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.Module.Adjointable.Completion
import MathlibExt.Analysis.CStarAlgebra.Module.DirectSum.Algebraic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
The identity is completed on the actual finite-support right module over `ℂ × ℂ`.
No completeness instance is supplied for the input module. Its completion uses the
producer's existing C-star-module construction and the original algebraic norm.
-/

namespace MathlibExtTest.CompletionIdentityConsumer

noncomputable section

open scoped CStarAlgebra CStarModule.Right RightActions
open CStarModule

set_option autoImplicit false

private abbrev Coeff := ℂ × ℂ

local instance : PartialOrder Coeffᵐᵒᵖ := CStarAlgebra.spectralOrder Coeffᵐᵒᵖ
local instance : StarOrderedRing Coeffᵐᵒᵖ := CStarAlgebra.spectralOrderedRing Coeffᵐᵒᵖ
private abbrev Fibres : ℕ → Type := fun _ => Coeff
private abbrev PreHilbert := DirectSum.Algebraic Coeff Fibres

attribute [local instance] CStarModule.completionCStarModule

private def identityOperator : AdjointableOperator.End Coeff PreHilbert := 1

private def completedIdentity :
    AdjointableOperator.End Coeff (UniformSpace.Completion PreHilbert) :=
  AdjointableOperator.completion identityOperator

private def basis : PreHilbert :=
  DirectSum.single (B := Coeff) (E := Fibres) 0 (1 : Coeff)

private theorem norm_basis : ‖basis‖ = 1 := by
  calc
    ‖basis‖ = ‖(1 : Coeff)‖ :=
      (DirectSum.single (B := Coeff) (E := Fibres) 0).norm_map (1 : Coeff)
    _ = 1 := by simp

private theorem completedIdentity_apply_coe (x : PreHilbert) :
    completedIdentity (x : UniformSpace.Completion PreHilbert) =
      (x : UniformSpace.Completion PreHilbert) := by
  simpa only [completedIdentity, identityOperator, AdjointableOperator.one_apply] using
    AdjointableOperator.completion_apply_coe identityOperator x

-- The public dense-input formula is exercised on an actual one-coordinate vector.
example :
    completedIdentity (basis : UniformSpace.Completion PreHilbert) =
      (basis : UniformSpace.Completion PreHilbert) :=
  completedIdentity_apply_coe basis

-- Continuity extends the same identity to every point of the actual completion.
example (z : UniformSpace.Completion PreHilbert) : completedIdentity z = z := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq completedIdentity.toContinuousLinearMap.continuous continuous_id) ?_
  intro x
  exact completedIdentity_apply_coe x

-- The inclusion has the original nonzero input norm, rather than a replacement norm.
example : ‖(basis : UniformSpace.Completion PreHilbert)‖ = 1 := by
  rw [UniformSpace.Completion.norm_coe, norm_basis]

-- Completion's operator-norm estimate and the unit-norm witness force exact norm one.
example : ‖completedIdentity‖ = 1 := by
  apply le_antisymm
  · calc
      ‖completedIdentity‖ ≤ ‖identityOperator‖ :=
        AdjointableOperator.completion_norm_le identityOperator
      _ ≤ 1 := by
        change ‖ContinuousLinearMap.id ℂ PreHilbert‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
  · have h := completedIdentity.toContinuousLinearMap.le_opNorm
      (basis : UniformSpace.Completion PreHilbert)
    change ‖completedIdentity (basis : UniformSpace.Completion PreHilbert)‖ ≤
      ‖completedIdentity‖ * ‖(basis : UniformSpace.Completion PreHilbert)‖ at h
    rw [completedIdentity_apply_coe, UniformSpace.Completion.norm_coe, norm_basis] at h
    simpa using h

end

end MathlibExtTest.CompletionIdentityConsumer
