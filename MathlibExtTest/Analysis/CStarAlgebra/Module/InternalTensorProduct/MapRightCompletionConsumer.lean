/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.CStarAlgebra.Module.InternalTensorProduct.MapRight.Completion
public import MathlibExt.Analysis.CStarAlgebra.Module.Compact
public import Mathlib.Tactic.NormNum

/-!
# A nonidentity commuting completed right factor

The actual scalar coefficient action is left multiplication. Multiplication by `i` commutes
with it and is not the identity. The completed right operator sends `1⊗1` to `1⊗i`; its
coefficient against `1⊗1` is `-i`, while its adjoint has coefficient `i`. All tensor norms
and actions are the public radical/completion factory data.
-/

noncomputable section
open scoped CStarAlgebra CStarModule.Right RightActions
open CStarModule CStarModule.InternalTensorProduct

namespace MathlibExtTest.MapRightCompletion

local instance : PartialOrder ℂᵐᵒᵖ := CStarAlgebra.spectralOrder ℂᵐᵒᵖ
local instance : StarOrderedRing ℂᵐᵒᵖ := CStarAlgebra.spectralOrderedRing ℂᵐᵒᵖ
local instance : CStarModule ℂᵐᵒᵖ ℂ := CStarModule.Right.selfModule

private abbrev phi := AdjointableOperator.leftRegular (B := ℂ)
private abbrev factor := phi Complex.I

private theorem commutes (b : ℂ) : Commute factor (phi b) := by
  change phi Complex.I * phi b = phi b * phi Complex.I
  simpa only [map_mul] using congrArg phi (mul_comm Complex.I b)

example : factor ≠ (1 : AdjointableOperator.End ℂ ℂ) := by
  intro h
  have hv := congrArg (fun T : AdjointableOperator.End ℂ ℂ ↦ T (1 : ℂ)) h
  norm_num [factor, phi, AdjointableOperator.leftRegular_apply] at hv
  have him := congrArg Complex.im hv
  norm_num at him

private abbrev Radical := RadicalTensor (E₁ := ℂ) phi
local instance : NormedAddCommGroup Radical := radicalTensorNormedAddCommGroup phi
local instance : NormedSpace ℂ Radical := radicalTensorNormedSpace phi
local instance : SMul ℂᵐᵒᵖ Radical := radicalRightAction phi
private abbrev Tensor := CompletedTensor (E₁ := ℂ) phi
local instance : CStarModule ℂᵐᵒᵖ Tensor := completedCStarModule phi
private abbrev point := completedPure phi (1 : ℂ) (1 : ℂ)

example : rightInner (B := ℂ) point point = 1 := by
  rw [rightInner_completedPure]
  norm_num [phi, AdjointableOperator.leftRegular_apply, CStarModule.Right.rightInner_self]

example : completedRightOperator phi factor commutes point = completedPure phi 1 Complex.I := by
  rw [completedRightOperator_pure]
  simp [factor, phi, AdjointableOperator.leftRegular_apply]

example : completedRightFactorCLM phi factor commutes point = completedPure phi 1 Complex.I := by
  have h := completedRightOperator_pure phi factor commutes (1 : ℂ) (1 : ℂ)
  change completedRightFactorCLM phi factor commutes point = completedPure phi 1 (factor 1) at h
  simpa [factor, phi, AdjointableOperator.leftRegular_apply] using h

example : rightInner (B := ℂ) (completedRightOperator phi factor commutes point) point =
    -Complex.I := by
  rw [completedRightOperator_pure, rightInner_completedPure]
  norm_num [factor, phi, AdjointableOperator.leftRegular_apply,
    CStarModule.Right.rightInner_self]

example : rightInner (B := ℂ)
    ((completedRightOperator phi factor commutes).adjoint point) point = Complex.I := by
  rw [completedRightOperator_adjoint_pure]
  have hstar : factor.adjoint (1 : ℂ) = -Complex.I := by
    change (star factor) (1 : ℂ) = -Complex.I
    rw [← map_star]
    norm_num [factor, phi, AdjointableOperator.leftRegular_apply]
  rw [hstar, rightInner_completedPure]
  norm_num [phi, AdjointableOperator.leftRegular_apply, CStarModule.Right.rightInner_self]

example : completedRightOperator phi factor commutes (0 : Tensor) = 0 := map_zero _

end MathlibExtTest.MapRightCompletion
