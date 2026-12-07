/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CoefficientNaturality

/-!
# Functorial coefficient families for change-of-rings Tor

For fixed f, M and a bidegree, the actual E₂ maps form a coefficient functor. Its earned
E₂ comparison is a natural isomorphism to the outer-derived coefficient family of the
actual S-module inner Tor. The actual total-homology coefficient maps likewise form a
functor naturally isomorphic to ordinary R-Tor. Identity and composition on the actual
page and total maps follow from their proved comparison squares and the invertibility
of the earned charts. No map compatibility is added as input data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual tensor coefficient transformation preserves identity maps. -/
theorem coefficientTransformation_id (f : R →+* S) (N : ModuleCat.{u} S) :
    coefficientTransformation f (𝟙 N) = 𝟙 (coefficientTensor f N) := by
  apply NatTrans.ext
  funext Y
  change (ModuleCat.restrictScalars f).map
    (((curriedTensor (ModuleCat.{u} S)).map (𝟙 N)).app Y) = 𝟙 _
  simp only [Functor.map_id, NatTrans.id_app]

/-- The actual tensor coefficient transformations preserve composition of module maps. -/
theorem coefficientTransformation_comp (f : R →+* S) {N N' N'' : ModuleCat.{u} S}
    (g : N ⟶ N') (h : N' ⟶ N'') :
    coefficientTransformation f (g ≫ h) =
      coefficientTransformation f g ≫ coefficientTransformation f h := by
  apply NatTrans.ext
  funext Y
  change (ModuleCat.restrictScalars f).map
    (((curriedTensor (ModuleCat.{u} S)).map (g ≫ h)).app Y) =
    (ModuleCat.restrictScalars f).map (((curriedTensor (ModuleCat.{u} S)).map g).app Y) ≫
      (ModuleCat.restrictScalars f).map (((curriedTensor (ModuleCat.{u} S)).map h).app Y)
  simp only [Functor.map_comp, NatTrans.comp_app]

/-- Outer coefficient Tor of the actual inner S-module Tor is a genuine coefficient family. -/
def outerTorFamily (f : R →+* S) (M : ModuleCat.{u} R) (p q : ℕ) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj N := (outerCoefficientTor f N p).obj ((innerScalarTor f q).obj M)
  map g := (NatTrans.leftDerived (coefficientTransformation f g) p).app _
  map_id N := by
    simp only [coefficientTransformation_id, NatTrans.leftDerived_id, NatTrans.id_app]
  map_comp g h := by
    simp only [coefficientTransformation_comp, NatTrans.leftDerived_comp, NatTrans.comp_app]

/-- Ordinary Tor over R with restricted S coefficients is a genuine coefficient family. -/
def ordinaryTorFamily (f : R →+* S) (M : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj N := abutment f N M n
  map g := abutmentCoefficientMap f g M n
  map_id N := by
    simp only [abutmentCoefficientMap, Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app]
  map_comp g h := by
    simp only [abutmentCoefficientMap, Functor.map_comp, NatTrans.leftDerived_comp, NatTrans.comp_app]

/-- The actual page-two maps form a coefficient functor, by their earned derived comparison. -/
def secondPageFamily (f : R →+* S) (M : ModuleCat.{u} R) (p q : ℕ) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj N := ((spectralSequence f N M).page 2).X (p, q)
  map g := ((coefficientSequenceMap f g M).hom 2).f (p, q)
  map_id N := by
    apply (cancel_mono (secondPageDerivedIso f N M p q).hom).1
    rw [secondPageDerivedIso_coefficient_naturality, Category.id_comp]
    change (secondPageDerivedIso f N M p q).hom ≫
      (outerTorFamily f M p q).map (𝟙 N) = (secondPageDerivedIso f N M p q).hom
    rw [Functor.map_id, Category.comp_id]
  map_comp g h := by
    apply (cancel_mono (secondPageDerivedIso f _ M p q).hom).1
    rw [secondPageDerivedIso_coefficient_naturality, Category.assoc,
      secondPageDerivedIso_coefficient_naturality, ← Category.assoc,
      secondPageDerivedIso_coefficient_naturality, Category.assoc]
    exact congrArg (fun a => (secondPageDerivedIso f _ M p q).hom ≫ a)
      ((outerTorFamily f M p q).map_comp g h)

/-- The actual E₂ coefficient family is naturally the outer-derived inner-Tor family. -/
def secondPageDerivedNatIso (f : R →+* S) (M : ModuleCat.{u} R) (p q : ℕ) :
    secondPageFamily f M p q ≅ outerTorFamily f M p q :=
  NatIso.ofComponents (fun N => secondPageDerivedIso f N M p q)
    (fun {N N'} g => secondPageDerivedIso_coefficient_naturality f g M p q)

/-- Actual total homology, with the same tensor coefficient bicomplex maps, is a functor. -/
def totalHomologyFamily (f : R →+* S) (M : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj N := ((coefficientBicomplex f N M).total (.down ℕ)).homology n
  map g := HomologicalComplex.homologyMap (total.map (coefficientBicomplexMap f g M) (.down ℕ)) n
  map_id N := by
    apply (cancel_mono (totalHomologyTorIso f N M n).hom).1
    rw [totalHomologyTorIso_coefficient_naturality, Category.id_comp]
    change (totalHomologyTorIso f N M n).hom ≫ (ordinaryTorFamily f M n).map (𝟙 N) =
      (totalHomologyTorIso f N M n).hom
    rw [Functor.map_id, Category.comp_id]
  map_comp g h := by
    apply (cancel_mono (totalHomologyTorIso f _ M n).hom).1
    rw [totalHomologyTorIso_coefficient_naturality, Category.assoc,
      totalHomologyTorIso_coefficient_naturality, ← Category.assoc,
      totalHomologyTorIso_coefficient_naturality, Category.assoc]
    exact congrArg (fun a => (totalHomologyTorIso f _ M n).hom ≫ a)
      ((ordinaryTorFamily f M n).map_comp g h)

/-- The actual total-homology family naturally computes ordinary R-Tor with restricted coefficients. -/
def totalHomologyTorNatIso (f : R →+* S) (M : ModuleCat.{u} R) (n : ℕ) :
    totalHomologyFamily f M n ≅ ordinaryTorFamily f M n :=
  NatIso.ofComponents (fun N => totalHomologyTorIso f N M n)
    (fun {N N'} g => totalHomologyTorIso_coefficient_naturality f g M n)

end ModuleCat.DerivedTensor.ChangeOfRingsTor
