/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
meta import Mathlib.Tactic.NormNum

/-!
The right unitor and the original coproduct mediator both take the sum of one included
Weil value and a scalar multiple of another included Weil value to `11 - 9ε`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace AugmentedWeilRightUnitMediatorTest

private abbrev W : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ 1
private abbrev S : AugmentedWeilAlgebra.{1} ℚ := trivialScalar ℚ
private abbrev T := tensorProduct ℚ W S
private def a : W.carrier := ULift.up (3, fun _ ↦ 5)
private def b : W.carrier := ULift.up (-4, fun _ ↦ 7)
private def r : S.carrier := ULift.up (-2)

private abbrev left := (forgetToCommAlgCat.map (tensorProductIncludeLeft ℚ W S)).hom
private abbrev right := (forgetToCommAlgCat.map (tensorProductIncludeRight ℚ W S)).hom
private def input : T.carrier := left a + right r * left b
private abbrev unitor := (forgetToCommAlgCat.map (tensorProductRightUnit ℚ W).hom).hom
private abbrev mediator := (forgetToCommAlgCat.map
  ((tensorProductIsBinaryCoproduct W S).desc
    (BinaryCofan.mk (𝟙 W) (fromScalarCoefficient ℚ W)))).hom

private theorem left_tmul (x : W.carrier) : left x = x ⊗ₜ[ℚ] (1 : S.carrier) := rfl
private theorem right_tmul (s : S.carrier) : right s = (1 : W.carrier) ⊗ₜ[ℚ] s := rfl

private theorem unitor_value : unitor input = a + algebraMap ℚ W.carrier (-2) * b := by
  rw [input, map_add, map_mul, left_tmul, right_tmul, left_tmul]
  simp only [tensorProductRightUnit_hom_tmul]
  change (1 : ℚ) • a + ((-2 : ℚ) • (1 : W.carrier)) * ((1 : ℚ) • b) = _
  rw [one_smul, one_smul, Algebra.smul_def, mul_one]

private theorem mediator_value : mediator input = a + algebraMap ℚ W.carrier (-2) * b := by
  change (forgetToCommAlgCat.map (tensorProductDesc (𝟙 W) (fromScalarCoefficient ℚ W))).hom
    input = _
  rw [input, map_add, map_mul, left_tmul, right_tmul, left_tmul]
  simp only [tensorProductDesc_tmul]
  change a * algebraMap ℚ W.carrier 1 +
    (1 * algebraMap ℚ W.carrier (-2)) * (b * algebraMap ℚ W.carrier 1) = _
  simp only [map_one, mul_one, one_mul]

private def read (z : W.carrier) : ℚ × ℚ := (z.down.fst, z.down.snd 0)

/-- Both routes evaluate the original inclusions with the same scalar and tangent readbacks. -/
example : read (unitor input) = (11, -9) ∧ read (mediator input) = (11, -9) := by
  rw [unitor_value, mediator_value]
  have h : read (a + algebraMap ℚ W.carrier (-2) * b) = (11, -9) := by
    rw [← Algebra.smul_def]
    change ((3 + (-2) • (-4) : ℚ), (5 + (-2) • 7 : ℚ)) = (11, -9)
    norm_num [smul_eq_mul]
  exact ⟨h, h⟩

end AugmentedWeilRightUnitMediatorTest
