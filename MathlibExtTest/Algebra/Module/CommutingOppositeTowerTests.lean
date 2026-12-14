/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.CommutingOpposite
public import Mathlib.Algebra.Module.ULift
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Ground scalars and an opposite rational action

Integers act through rational scalars on a lifted rational module.
The canonical opposite action respects the ground scalar tower:
scaling the opposite rational two by three and acting on four gives
the same nonzero value twenty-four as scaling the resulting action.
-/

@[expose] public section
noncomputable section

namespace OppositeTowerExamples

private abbrev U := ULift.{1} ℚ

private abbrev canonicalSMul : SMul ℚᵐᵒᵖ U :=
  (Module.oppositeOfCommutingAction ℚ U).toDistribMulAction.toDistribSMul.toSMul

private def canonicalAct (a : ℚᵐᵒᵖ) (x : U) : U :=
  @SMul.smul ℚᵐᵒᵖ U canonicalSMul a x

private def canonicalScale (r : ℤ) (a : ℚᵐᵒᵖ) : ℚᵐᵒᵖ :=
  MulOpposite.op (r • a.unop)

private theorem canonicalAct_ground (a : ℚᵐᵒᵖ) (x : U) :
    canonicalAct a x = a.unop • x :=
  Module.oppositeOfCommutingAction_smul ℚ U a x

private theorem canonicalAct_native (a : ℚᵐᵒᵖ) (x : U) :
    canonicalAct a x = a • x :=
  (canonicalAct_ground a x).trans (unop_smul_eq_smul a x)

private theorem canonicalScale_native (r : ℤ) (a : ℚᵐᵒᵖ) :
    canonicalScale r a = r • a := by
  apply MulOpposite.unop_injective
  change r • a.unop = (r • a).unop
  exact (map_zsmul (MulOpposite.opAddEquiv : ℚ ≃+ ℚᵐᵒᵖ).symm r a).symm

private theorem canonical_tower (r : ℤ) (a : ℚᵐᵒᵖ) (x : U) :
    canonicalAct (canonicalScale r a) x = r • canonicalAct a x := by
  letI := Module.oppositeOfCommutingAction ℚ U
  letI : SMul ℤ ℚᵐᵒᵖ := (MulOpposite.instSMul : SMul ℤ ℚᵐᵒᵖ)
  letI : SMul ℚᵐᵒᵖ U := canonicalSMul
  letI : IsScalarTower ℤ ℚᵐᵒᵖ U :=
    Module.oppositeOfCommutingAction_isScalarTower ℚ U (R := ℤ)
  exact smul_assoc r a x

example :
    (letI := Module.oppositeOfCommutingAction ℚ U;
      ((3 : ℤ) • MulOpposite.op (2 : ℚ)) • (ULift.up 4 : U) =
        (3 : ℤ) • (MulOpposite.op (2 : ℚ) • (ULift.up 4 : U))) ∧
    (letI := Module.oppositeOfCommutingAction ℚ U;
      ((3 : ℤ) • MulOpposite.op (2 : ℚ)) • (ULift.up 4 : U) = ULift.up 24) := by
  constructor
  · simpa only [canonicalAct_native, canonicalScale_native] using
      canonical_tower (3 : ℤ) (MulOpposite.op (2 : ℚ)) (ULift.up 4 : U)
  · change ((3 : ℤ) • MulOpposite.op (2 : ℚ)) • (ULift.up 4 : U) = ULift.up 24
    rw [← canonicalScale_native, ← canonicalAct_native, canonicalAct_ground]
    unfold canonicalScale
    rw [MulOpposite.unop_op]
    apply ULift.ext
    change ((3 : ℤ) • (2 : ℚ)) * (4 : ℚ) = (24 : ℚ)
    norm_num

end OppositeTowerExamples
