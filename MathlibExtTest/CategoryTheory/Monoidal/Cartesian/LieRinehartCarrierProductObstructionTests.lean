/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartCarrierProductObstruction

/-! The two ordinary polynomial derivations `0` and `∂/∂X` obstruct the carrier product. -/

open CategoryTheory Limits Polynomial
open CategoryTheory.LieRinehartObjCat.TypeDerivations
open scoped RingObj CommRingObj

noncomputable section

namespace LieRinehartCarrierProductObstructionTest

attribute [local instance] commRingObj

private abbrev D := Derivation ℚ ℚ[X] ℚ[X]
private abbrev dx : D := Polynomial.derivative'

example : (0 : D) (Polynomial.X : ℚ[X]) = 0 := rfl

example : dx (Polynomial.X : ℚ[X]) = 1 := by
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X]

example : IsLimit polynomialDerivationFan := polynomialDerivationFanIsLimit

example : BinaryFan.IsLimit.lift polynomialDerivationFanIsLimit
    (𝟙 polynomialDerivations) (𝟙 polynomialDerivations) = 𝟙 polynomialDerivations :=
  derivationsIsTerminal.hom_ext _ _

example : polynomialDerivationCarrierDiagonal dx = (dx, dx) := rfl

example : polynomialDerivationCarrierDiagonal 0 = ((0 : D), (0 : D)) := rfl

example : ¬ ∃ l : PUnit ⟶ D,
    l ≫ polynomialDerivationCarrierFan.fst = constantPoint (0 : D) ∧
    l ≫ polynomialDerivationCarrierFan.snd = constantPoint dx := by
  rintro ⟨l, h₁, h₂⟩
  have hz : l PUnit.unit = (0 : D) := ConcreteCategory.congr_hom h₁ PUnit.unit
  have hd : l PUnit.unit = dx := ConcreteCategory.congr_hom h₂ PUnit.unit
  have he := congrArg (fun d : D ↦ d (Polynomial.X : ℚ[X])) (hz.symm.trans hd)
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X] at he
  exact zero_ne_one he

example : ¬ PreservesLimit (pair polynomialDerivations polynomialDerivations)
    polynomialDerivationForget := polynomialDerivationForget_not_preserves_pair

#print axioms polynomialDerivationFanIsLimit
#print axioms polynomialDerivationForget_not_preserves_pair

end LieRinehartCarrierProductObstructionTest
