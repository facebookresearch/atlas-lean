/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovOrdinaryCoefficient
public import MathlibExt.CategoryTheory.Triangulated.SpectralObject.MapNaturalTransformation
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# Coefficient morphisms of Postnikov spectral sequences

The right-derived coefficient transformation induces a morphism of the
finite Postnikov spectral sequences. Its second page agrees with the ordinary
coefficient chart. These morphisms preserve identities and composition and
commute with maps of input objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.FinitePostnikov

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- The spectral-object action agrees with the interval coefficient construction. -/
theorem rightDerivedCoefficientMap_eq_generic (α : F ⟶ G) (X : DerivedCategory C) :
    rightDerivedCoefficientMap α X =
      (α.rightDerivedFunctorPlus.mapTriangulatedSpectralObject ℤ).app
        ((spectralObjectFunctor (C := C)).obj X) := by
  apply CategoryTheory.Triangulated.SpectralObject.hom_ext
  apply NatTrans.ext
  funext A
  rfl

private theorem cohomologyCoefficientMap_eq_generic (α : F ⟶ G)
    (X : DerivedCategory C) :
    cohomologyCoefficientMap α X =
      (CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
        (DerivedCategory.Plus.homologyFunctor D 0) ℤ).map
          ((α.rightDerivedFunctorPlus.mapTriangulatedSpectralObject ℤ).app
            ((spectralObjectFunctor (C := C)).obj X)) := by
  change (CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor D 0) ℤ).map (rightDerivedCoefficientMap α X) = _
  rw [rightDerivedCoefficientMap_eq_generic]

/-- An additive coefficient transformation induces a Postnikov spectral-sequence morphism. -/
def coefficientSpectralSequenceMap (α : F ⟶ G) (X : DerivedCategory C) :
    spectralSequence F X ⟶ spectralSequence G X :=
  ((CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor D 0) ℤ).map
        ((α.rightDerivedFunctorPlus.mapTriangulatedSpectralObject ℤ).app
          ((spectralObjectFunctor (C := C)).obj X))).spectralSequenceMap
    CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt

/-- Each page component is the spectral-object page map. -/
@[simp]
theorem coefficientSpectralSequenceMap_hom (α : F ⟶ G) (X : DerivedCategory C)
    (r : ℤ) (hr : 2 ≤ r) :
    (coefficientSpectralSequenceMap α X).hom r hr =
      (cohomologyCoefficientMap α X).spectralSequencePageMap
        CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt r hr := by
  rw [coefficientSpectralSequenceMap,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_hom,
    ← cohomologyCoefficientMap_eq_generic]

/-- The second page agrees with the page-two coefficient map. -/
@[simp]
theorem coefficientSpectralSequenceMap_pageTwo (α : F ⟶ G) (X : DerivedCategory C) :
    (coefficientSpectralSequenceMap α X).hom 2 = pageTwoCoefficientMap α X := by
  simpa only [pageTwoCoefficientMap] using
    coefficientSpectralSequenceMap_hom α X 2 (le_refl _)

/-- Coefficient spectral-sequence maps preserve identities. -/
@[simp]
theorem coefficientSpectralSequenceMap_id (X : DerivedCategory C) :
    coefficientSpectralSequenceMap (𝟙 F) X = 𝟙 (spectralSequence F X) := by
  simp only [coefficientSpectralSequenceMap, NatTrans.rightDerivedFunctorPlus_id,
    NatTrans.mapTriangulatedSpectralObject_id, NatTrans.id_app, Functor.map_id,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_id]

/-- Coefficient spectral-sequence maps preserve composition. -/
@[reassoc]
theorem coefficientSpectralSequenceMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (X : DerivedCategory C) :
    coefficientSpectralSequenceMap (α ≫ β) X =
      coefficientSpectralSequenceMap α X ≫ coefficientSpectralSequenceMap β X := by
  simp only [coefficientSpectralSequenceMap, NatTrans.rightDerivedFunctorPlus_comp,
    NatTrans.mapTriangulatedSpectralObject_comp, NatTrans.comp_app, Functor.map_comp,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]

/-- Input maps commute with coefficient maps on the spectral sequences. -/
@[reassoc]
theorem coefficientSpectralSequenceMap_naturality (α : F ⟶ G)
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    ((cohomologyFunctor F).map f).spectralSequenceMap
        CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt ≫
      coefficientSpectralSequenceMap α Y =
    coefficientSpectralSequenceMap α X ≫
      ((cohomologyFunctor G).map f).spectralSequenceMap
        CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt := by
  have h := (α.rightDerivedFunctorPlus.mapTriangulatedSpectralObject ℤ).naturality
    ((spectralObjectFunctor (C := C)).map f)
  have hH := congrArg
    ((CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor D 0) ℤ).map) h
  simp only [Functor.map_comp] at hH
  unfold coefficientSpectralSequenceMap
  rw [← CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp,
    ← CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]
  exact congrArg (fun φ => φ.spectralSequenceMap
    CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt) hH

/-- The second-page map agrees with `R^pα(H^q(X))` in nonnegative derived degrees. -/
@[reassoc]
theorem coefficientSpectralSequenceMap_ordinary (α : F ⟶ G)
    (X : DerivedCategory C) (p : ℕ) (q : ℤ) :
    ((coefficientSpectralSequenceMap α X).hom 2).f ((p : ℤ), q) ≫
        (pageTwoRightDerivedIso G X p q).hom =
      (pageTwoRightDerivedIso F X p q).hom ≫
        (α.rightDerived p).app ((homologyFunctor C q).obj X) := by
  rw [coefficientSpectralSequenceMap_pageTwo]
  exact pageTwoRightDerivedIso_coefficient α X p q

/-- The ordinary coefficient chart holds in every integer bidegree. -/
@[reassoc]
theorem coefficientSpectralSequenceMap_ordinaryInt (α : F ⟶ G)
    (X : DerivedCategory C) (p q : ℤ) :
    ((coefficientSpectralSequenceMap α X).hom 2).f (p, q) ≫
        (pageTwoRightDerivedIntIso G X p q).hom =
      (pageTwoRightDerivedIntIso F X p q).hom ≫
        rightDerivedIntCoefficient α ((homologyFunctor C q).obj X) p := by
  rw [coefficientSpectralSequenceMap_pageTwo]
  exact pageTwoRightDerivedIntIso_coefficient α X p q

/-- The ordinary coefficient chart holds for cochain-complex representatives. -/
@[reassoc]
theorem coefficientSpectralSequenceMap_ordinaryComplex (α : F ⟶ G)
    (A : CochainComplex C ℤ) (p : ℕ) (q : ℤ) :
    ((coefficientSpectralSequenceMap α (DerivedCategory.Q.obj A)).hom 2).f ((p : ℤ), q) ≫
        (pageTwoRightDerivedComplexIso G A p q).hom =
      (pageTwoRightDerivedComplexIso F A p q).hom ≫
        (α.rightDerived p).app (A.homology q) := by
  rw [coefficientSpectralSequenceMap_pageTwo]
  exact pageTwoRightDerivedComplexIso_coefficient α A p q

/-- Components with negative first degree vanish. -/
theorem coefficientSpectralSequenceMap_negative (α : F ⟶ G)
    (X : DerivedCategory C) (p q : ℤ) (hp : p < 0) :
    ((coefficientSpectralSequenceMap α X).hom 2).f (p, q) = 0 :=
  (isZero_pageTwo_of_negative F X p q hp).eq_of_src _ _

end DerivedCategory.FinitePostnikov
