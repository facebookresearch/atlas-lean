/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.RegularLocalRing.Smooth

/-!
# Tests for smooth algebras over regular rings
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.RegularLocalRing.Smooth

/-- A smooth algebra over a regular ring is regular. -/
example (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [IsRegularRing R]
    [Algebra.Smooth R S] : IsRegularRing S :=
  IsRegularRing.of_smooth (R := R)

/-- A smooth algebra over a field is regular: its local rings are regular local rings. -/
example (k S : Type) [Field k] [CommRing S] [Algebra k S] [Algebra.Smooth k S] (q : Ideal S)
    [q.IsPrime] : IsRegularLocalRing (Localization.AtPrime q) :=
  have := IsRegularRing.of_smooth (R := k) (S := S)
  IsRegularRing.isRegularLocalRing_localization q

/-- A smooth algebra over a discrete valuation ring is regular. -/
example (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] : IsRegularRing S :=
  IsRegularRing.of_smooth (R := R)

/-- An étale algebra over a discrete valuation ring is regular. -/
example (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] : IsRegularRing S :=
  IsRegularRing.of_etale (R := R)

/-- A polynomial ring over a field is regular, through smoothness. -/
example (k : Type) [Field k] : IsRegularRing (MvPolynomial (Fin 3) k) :=
  IsRegularRing.of_smooth (R := k)

/-- Regularity can be checked on a cover by basic opens. -/
example (S : Type) [CommRing S] [IsNoetherianRing S] (s : Set S) (hs : Ideal.span s = ⊤)
    (h : ∀ x ∈ s, IsRegularRing (Localization.Away x)) : IsRegularRing S :=
  IsRegularRing.of_span_eq_top s hs h

end MathlibExtTest.RingTheory.RegularLocalRing.Smooth
