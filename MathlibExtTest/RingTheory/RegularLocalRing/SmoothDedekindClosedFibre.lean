/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.RegularLocalRing.SmoothDedekindClosedFibre

/-!
# Tests for smooth algebras over a Dedekind domain at the generic points of a closed fibre
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.RegularLocalRing.SmoothDedekindClosedFibre

/-- Over the integers: a smooth `ℤ`-algebra localized at a prime minimal over `m B`, for a nonzero
prime `m` of `ℤ`, is a discrete valuation ring. -/
example (B : Type) [CommRing B] [Algebra ℤ B] [Algebra.Smooth ℤ B] (m : Ideal ℤ) [m.IsPrime]
    (hm : m ≠ ⊥) {q : Ideal B} [q.IsPrime]
    (hq : q ∈ (Ideal.map (algebraMap ℤ B) m).minimalPrimes)
    [IsDomain (Localization.AtPrime q)] :
    IsDiscreteValuationRing (Localization.AtPrime q) :=
  Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain hm hq _

/-- The ring statement applies with the base and the algebra in different universes. -/
example (R : Type) (B : Type 1) [CommRing R] [IsDedekindDomain R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (m : Ideal R) [m.IsPrime] (hm : m ≠ ⊥) {q : Ideal B} [q.IsPrime]
    (hq : q ∈ (Ideal.map (algebraMap R B) m).minimalPrimes)
    [IsDomain (Localization.AtPrime q)] :
    IsDiscreteValuationRing (Localization.AtPrime q) :=
  Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain hm hq _

end MathlibExtTest.RingTheory.RegularLocalRing.SmoothDedekindClosedFibre
