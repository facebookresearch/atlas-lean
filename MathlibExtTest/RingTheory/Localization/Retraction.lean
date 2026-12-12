/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Localization.Retraction
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Tests for `MathlibExt.RingTheory.Localization.Retraction`. -/

namespace LocalizationRetractionTest

#check @IsLocalization.bijective_of_leftInverse_of_injective

/-- The lemma applies to the fraction field of a discrete valuation ring. -/
example {R K A : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing A] (φ : R →+* A) (ρ : A →+* R)
    (hρ : Function.LeftInverse ρ φ) (ψ : A →+* K) (hψ : Function.Injective ψ)
    (hψφ : ψ.comp φ = algebraMap R K) : Function.Surjective φ :=
  (IsLocalization.bijective_of_leftInverse_of_injective (nonZeroDivisors R) φ ρ hρ ψ hψ
    hψφ).2

end LocalizationRetractionTest
