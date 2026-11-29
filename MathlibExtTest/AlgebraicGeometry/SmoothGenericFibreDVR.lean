/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothGenericFibreDVR

/-!
# Tests for local rings of smooth schemes at generic points of the special fibre
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmoothGenericFibreDVR

open IsLocalRing CategoryTheory _root_.AlgebraicGeometry

universe u

/-- For a smooth algebra `B` over a DVR and a prime `q` minimal over `m_R B`, the localization
`B_q` is a DVR whose maximal ideal is `m_R B_q`. -/
example (R B : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B]
    [Algebra R B] [Algebra.Smooth R B] (q : Ideal B) [q.IsPrime]
    (hq : q ∈ (Ideal.map (algebraMap R B) (maximalIdeal R)).minimalPrimes) :
    haveI := Algebra.Smooth.isDomain_localization R q (Localization.AtPrime q)
    IsDiscreteValuationRing (Localization.AtPrime q) ∧
      maximalIdeal (Localization.AtPrime q) =
        Ideal.map ((algebraMap B _).comp (algebraMap R B)) (maximalIdeal R) :=
  have := Algebra.Smooth.isDomain_localization R q (Localization.AtPrime q)
  ⟨(Algebra.Smooth.isDiscreteValuationRing_localization_of_mem_minimalPrimes hq _).1,
    Algebra.Smooth.maximalIdeal_localization_eq_map_of_mem_minimalPrimes hq _⟩

/-- At a generic point of the special fibre of a smooth scheme over a DVR, the local ring is a DVR
and the image of a uniformizer of the base generates its maximal ideal. -/
example (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R] (X : Scheme.{u})
    (f : X ⟶ Spec R) [Smooth f] (η : X) (hη : f η = closedPoint R)
    (hgen : ∀ y, y ⤳ η → f y = closedPoint R → y = η) (ϖ : R) (hϖ : Irreducible ϖ) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) ∧
      maximalIdeal (X.presheaf.stalk η) =
        Ideal.span {((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial) ϖ} :=
  ⟨(isDiscreteValuationRing_stalk_of_smooth f hη hgen).1,
    ((isDiscreteValuationRing_stalk_of_smooth f hη hgen).2 ϖ hϖ).1⟩

end MathlibExtTest.AlgebraicGeometry.SmoothGenericFibreDVR
