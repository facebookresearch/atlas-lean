/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.CStarAlgebra.Module.RightSubmodule
public import MathlibExt.Analysis.CStarAlgebra.Module.Unitary.Dense
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Restricted scalar inner products and a nonidentity dense extension

The top and bottom right submodules retain the original complex norm and action. On the top
submodule the inner product of `i` and `1` is `-i`. The dense maps `e(x)=2x` and `f(x)=2ix`
have the same scalar-valued Gram form. Their actual unitary extension sends `6` to `6i`.
-/

noncomputable section
open scoped CStarAlgebra CStarModule.Right RightActions
open CStarModule

namespace MathlibExtTest.RightSubmoduleAndDenseUnitary

local instance : PartialOrder ℂᵐᵒᵖ := CStarAlgebra.spectralOrder ℂᵐᵒᵖ
local instance : StarOrderedRing ℂᵐᵒᵖ := CStarAlgebra.spectralOrderedRing ℂᵐᵒᵖ
local instance : CStarModule ℂᵐᵒᵖ ℂ := CStarModule.Right.selfModule

private abbrev Whole := RightSubmodule.top (B := ℂ) (E := ℂ)
private abbrev Zero := RightSubmodule.bot (B := ℂ) (E := ℂ)
private def point : Whole := ⟨Complex.I, RightSubmodule.mem_top Complex.I⟩
private def onePoint : Whole := ⟨1, RightSubmodule.mem_top (1 : ℂ)⟩

example : CStarModule ℂᵐᵒᵖ Whole := inferInstance
example : CStarModule ℂᵐᵒᵖ Zero := inferInstance

example : Complex.I ∈ Whole ∧ Complex.I ∉ Zero := by
  constructor
  · exact RightSubmodule.mem_top Complex.I
  · rw [RightSubmodule.mem_bot]
    norm_num

example : rightInner (B := ℂ) point onePoint = -Complex.I := by
  rw [RightSubmodule.rightInner_coe]
  norm_num [point, onePoint, CStarModule.Right.rightInner_self]

example : inner ℂᵐᵒᵖ point onePoint = inner ℂᵐᵒᵖ (point : ℂ) (onePoint : ℂ) :=
  RightSubmodule.inner_coe Whole point onePoint

example : Whole.subtypeLIE point = Complex.I ∧ ‖Whole.subtypeLIE point‖ = 1 := by
  constructor
  · rfl
  · norm_num [RightSubmodule.subtypeLIE_apply, point]

example : ((point <• (2 : ℂ) : Whole) : ℂ) = 2 * Complex.I := by
  rw [RightSubmodule.coe_right_smul]
  change Complex.I * 2 = 2 * Complex.I
  exact mul_comm _ _

private def eEquiv : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) (by norm_num)

private def fEquiv : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (2 * Complex.I) (by norm_num)

private abbrev e := eEquiv.toLinearMap
private abbrev f := fEquiv.toLinearMap
private theorem e_apply (x : ℂ) : e x = 2 * x := rfl
private theorem f_apply (x : ℂ) : f x = (2 * Complex.I) * x := rfl
private theorem e_dense : DenseRange e := eEquiv.surjective.denseRange
private theorem f_dense : DenseRange f := fEquiv.surjective.denseRange

private theorem sameGram (x y : ℂ) :
    rightInner (B := ℂ) (f x) (f y) = rightInner (B := ℂ) (e x) (e y) := by
  rw [CStarModule.Right.rightInner_self, CStarModule.Right.rightInner_self,
    e_apply, e_apply, f_apply, f_apply]
  simp [star_mul, mul_assoc, mul_comm, mul_left_comm] ;
    ring_nf ; simp [Complex.I_sq]

private def extended : UnitaryEquiv ℂ ℂ ℂ :=
  UnitaryEquiv.ofDenseLinearMaps e f e_dense f_dense sameGram

example (x : ℂ) : extended (e x) = f x :=
  UnitaryEquiv.ofDenseLinearMaps_apply e f e_dense f_dense sameGram x

example : extended (6 : ℂ) = 6 * Complex.I := by
  have h := UnitaryEquiv.ofDenseLinearMaps_apply e f e_dense f_dense sameGram (3 : ℂ)
  have he : e (3 : ℂ) = 6 := by rw [e_apply]; norm_num
  have hf : f (3 : ℂ) = 6 * Complex.I := by rw [f_apply]; ring
  rw [he, hf] at h
  exact h

example : extended.toAdjointable.adjoint (6 * Complex.I) = (6 : ℂ) := by
  have h := UnitaryEquiv.ofDenseLinearMaps_adjoint_apply
    e f e_dense f_dense sameGram (3 : ℂ)
  have he : e (3 : ℂ) = 6 := by rw [e_apply]; norm_num
  have hf : f (3 : ℂ) = 6 * Complex.I := by rw [f_apply]; ring
  rw [he, hf] at h
  exact h

example : extended (0 : ℂ) = 0 := map_zero _

end MathlibExtTest.RightSubmoduleAndDenseUnitary
