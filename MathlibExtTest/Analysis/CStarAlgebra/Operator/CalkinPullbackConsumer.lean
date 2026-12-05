/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Analysis.CStarAlgebra.Operator.CalkinPullback

/-! Scalar-Hilbert operator pullback values with an actual nonzero compact operator. -/

noncomputable section

namespace MathlibExtTest.CalkinPullbackConsumer

open CalkinAlgebra

private abbrev ScalarOperator := ℂ →L[ℂ] ℂ

private def compactI : CompactCoefficients ℂ :=
  ⟨Complex.I • (1 : ScalarOperator),
    isCompactOperator_of_locallyCompactSpace_rng (Complex.I • (1 : ScalarOperator))⟩

private def zeroCalkin : ℂ →⋆ₙₐ[ℂ] CalkinAlgebra ℂ ℂ := 0

private def scalarOperatorPair : operatorPullback zeroCalkin :=
  NonUnitalCStarPullback.mk
    (classStarMap (H := ℂ)).toNonUnitalStarAlgHom zeroCalkin
    (compactI : ScalarOperator) (1 + Complex.I) (by
      change classStarMap (H := ℂ) (compactI : ScalarOperator) = 0
      exact (classStarMap_eq_zero_iff _).mpr compactI.property)

private def zeroOperatorExtension : CStarExtension ℂ (CompactCoefficients ℂ) :=
  operatorExtension zeroCalkin

example : NonUnitalCStarAlgebra (CompactCoefficients ℂ) := inferInstance

example : NonUnitalCStarAlgebra (operatorPullback zeroCalkin) := inferInstance

example :
    zeroOperatorExtension.quotient scalarOperatorPair = 1 + Complex.I ∧
      operatorPullbackRepresentation zeroCalkin scalarOperatorPair 1 = Complex.I := by
  constructor
  · change (operatorExtension zeroCalkin).quotient scalarOperatorPair = 1 + Complex.I
    rw [operatorExtension_quotient_apply, operatorPullbackQuotient_apply]
    rfl
  · rw [operatorPullbackRepresentation_apply]
    change (Complex.I • (1 : ScalarOperator)) (1 : ℂ) = Complex.I
    simp

example :
    operatorPullbackRepresentation zeroCalkin (zeroOperatorExtension.inclusion compactI) 1 =
      Complex.I ∧ zeroOperatorExtension.quotient (zeroOperatorExtension.inclusion compactI) = 0 := by
  have hi : zeroOperatorExtension.inclusion compactI = operatorPullbackInclusion zeroCalkin compactI :=
    operatorExtension_inclusion_apply zeroCalkin compactI
  constructor
  · rw [hi]
    change (Complex.I • (1 : ScalarOperator)) (1 : ℂ) = Complex.I
    simp
  · rw [hi]
    exact (operatorExtension_quotient_apply zeroCalkin
      (operatorPullbackInclusion zeroCalkin compactI)).trans rfl

end MathlibExtTest.CalkinPullbackConsumer
