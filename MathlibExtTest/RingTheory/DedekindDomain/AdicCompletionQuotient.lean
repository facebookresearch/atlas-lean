/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.DedekindDomain.AdicCompletionQuotient
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tests for quotients of the adic completion integers by powers of the maximal ideal
-/

open IsDedekindDomain HeightOneSpectrum

section Dedekind

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] (𝔭 : HeightOneSpectrum A)

/-- The isomorphism sends the class of `a` to the class of its image. -/
example (n : ℕ) (a : A) :
    𝔭.quotientPowEquiv (K := K) n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (algebraMap A (𝔭.adicCompletionIntegers K) a) :=
  rfl

/-- For `n = 1`, the map to the residue field of the completion is bijective. -/
example : Function.Bijective (Ideal.quotientMap
    (IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^ 1)
    (algebraMap A (𝔭.adicCompletionIntegers K))
    (𝔭.asIdeal_pow_le_comap_maximalIdeal_pow 1)) :=
  𝔭.quotientMap_pow_bijective 1

/-- An element of `A` whose image is in `𝔪̂ ^ n` lies in `𝔭 ^ n`. -/
example (n : ℕ) (a : A)
    (ha : algebraMap A (𝔭.adicCompletionIntegers K) a ∈
      IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^ n) :
    a ∈ 𝔭.asIdeal ^ n :=
  𝔭.comap_maximalIdeal_pow_le n ha

end Dedekind

section DVR

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- A uniformizer of a discrete valuation ring generates the maximal ideal of the completion. -/
example {ϖ : A} (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal
        ((IsDiscreteValuationRing.maximalIdeal A).adicCompletionIntegers K) =
      Ideal.span {(algebraMap A
        ((IsDiscreteValuationRing.maximalIdeal A).adicCompletionIntegers K) ϖ)} :=
  (IsDiscreteValuationRing.adicCompletion_properties (K := K) hϖ).2.2.2.1

/-- The completion of `ℚ_[p]` for the valuation of `ℤ_[p]`. -/
example (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing
        ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).adicCompletionIntegers ℚ_[p]) ∧
      ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
        (IsLocalRing.maximalIdeal
          ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).adicCompletionIntegers ℚ_[p]) ^ n)
        (algebraMap ℤ_[p]
          ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).adicCompletionIntegers ℚ_[p]))
        ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal_pow_le_comap_maximalIdeal_pow n)) :=
  have h := IsDiscreteValuationRing.adicCompletion_properties (K := ℚ_[p]) PadicInt.irreducible_p
  ⟨h.1, h.2.2.2.2⟩

end DVR
