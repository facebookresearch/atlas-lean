/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitMappedHomologyRowNat
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Canonical derived readers of actual split mapped homology rows

The original mapped-cell row comparison is natural for actual bicomplex
morphisms and arbitrary transformations between additive coefficient functors.
A recorded projective resolution of the source homology row gives a canonical
reader using the native derived-functor computing isomorphism.

The row equality is actual resolution data. Neither an expected derived
comparison nor preservation of homology by the coefficient functor is a
hypothesis. The naturality of native derived morphisms uses only the original
augmentation equation of a map of resolutions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {P P' : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}
  (F : C ⥤ D) [F.Additive]

-- Each notation expands to the existing native functor composition.
local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex C (.down ℤ)) ⋙
    (homologyFunctor C (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "rowD" i =>
  (HomologicalComplex₂.flipFunctor D (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex D (.down ℤ)) ⋙
    (homologyFunctor D (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "F₂" => (F.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)

/-- The original mapped-cell row comparison commutes with an actual bicomplex map. -/
@[reassoc]
theorem splitMappedHomologyRowNatIso_naturality
    (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))
    (t : ∀ r : ℕ, Splitting (P'.flip.X (r : ℤ))) (φ : P ⟶ P') (i : ℤ) :
    (rowD i).map (F₂.map φ) ≫ (splitMappedHomologyRowNatIso P' F t i).hom =
      (splitMappedHomologyRowNatIso P F s i).hom ≫
        (F.mapHomologicalComplex (.down ℕ)).map ((rowC i).map φ) := by
  ext r
  change homologyMap ((F.mapHomologicalComplex (.down ℤ)).map
      (((HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map φ).f (r : ℤ))) i ≫
        ((t r).mapHomologyIso F i).hom =
      ((s r).mapHomologyIso F i).hom ≫
        F.map (homologyMap
          (((HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map φ).f (r : ℤ)) i)
  exact (s r).mapHomologyIso_naturality (t r)
    (((HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map φ).f (r : ℤ)) F i

section Coefficients

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
local notation "G₂" => (G.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)
local notation "α₂" =>
  NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex α (.down ℤ)) (.down ℤ)

/-- Coefficient naturality uses the original component transformation on mapped cells. -/
@[reassoc]
theorem splitMappedHomologyRowNatIso_coefficient
    (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ))) (i : ℤ) :
    (rowD i).map (α₂.app P) ≫ (splitMappedHomologyRowNatIso P G s i).hom =
      (splitMappedHomologyRowNatIso P F s i).hom ≫
        (NatTrans.mapHomologicalComplex α (.down ℕ)).app ((rowC i).obj P) := by
  ext r
  let K := P.flip.X (r : ℤ)
  letI := (s r).preservesLeftHomologyOf F i
  letI := (s r).preservesRightHomologyOf F i
  letI := (s r).preservesLeftHomologyOf G i
  letI := (s r).preservesRightHomologyOf G i
  change ShortComplex.homologyMap ((K.sc i).mapNatTrans α) ≫
      ((K.sc i).mapHomologyIso G).hom =
    ((K.sc i).mapHomologyIso F).hom ≫ α.app (K.homology i)
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The two native naturality squares give the original joint coefficient/bicomplex square. -/
@[reassoc]
theorem splitMappedHomologyRowNatIso_joint
    (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))
    (t : ∀ r : ℕ, Splitting (P'.flip.X (r : ℤ))) (φ : P ⟶ P') (i : ℤ) :
    (rowD i).map (F₂.map φ ≫ α₂.app P') ≫
        (splitMappedHomologyRowNatIso P' G t i).hom =
      (splitMappedHomologyRowNatIso P F s i).hom ≫
        (F.mapHomologicalComplex (.down ℕ)).map ((rowC i).map φ) ≫
          (NatTrans.mapHomologicalComplex α (.down ℕ)).app ((rowC i).obj P') := by
  rw [Functor.map_comp, Category.assoc, splitMappedHomologyRowNatIso_coefficient,
    ← Category.assoc, splitMappedHomologyRowNatIso_naturality, Category.assoc]

end Coefficients

section Derived

variable [HasProjectiveResolutions C]
local notation "H" p => homologyFunctor D (.down ℕ) p

/-- The actual recorded row resolution gives a canonical native derived reader. -/
def splitMappedHomologyRowNatDerivedIso
    (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ))) (i : ℤ)
    {X : C} (R : ProjectiveResolution X) (hR : R.complex = (rowC i).obj P) (p : ℕ) :
    ((rowD i).obj (F₂.obj P)).homology p ≅ (F.leftDerived p).obj X :=
  (H p).mapIso (splitMappedHomologyRowNatIso P F s i) ≪≫
    ((F.mapHomologicalComplex (.down ℕ) ⋙ H p).mapIso (eqToIso hR)).symm ≪≫
    (R.isoLeftDerivedObj F p).symm

variable {F}

/-- The canonical reader commutes with every coefficient transformation, including noninvertible
ones, by the native computing equation on the same recorded resolution. -/
@[reassoc]
theorem splitMappedHomologyRowNatDerivedIso_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ))) (i : ℤ)
    {X : C} (R : ProjectiveResolution X) (hR : R.complex = (rowC i).obj P) (p : ℕ) :
    homologyMap ((rowD i).map
        ((NatTrans.mapHomologicalComplex
          (NatTrans.mapHomologicalComplex α (.down ℤ)) (.down ℤ)).app P)) p ≫
        (splitMappedHomologyRowNatDerivedIso G s i R hR p).hom =
      (splitMappedHomologyRowNatDerivedIso F s i R hR p).hom ≫
        (NatTrans.leftDerived α p).app X := by
  let η := Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.down ℕ)) (H p)
  let e : R.complex ≅ (rowC i).obj P := eqToIso hR
  let HF := F.mapHomologicalComplex (.down ℕ) ⋙ H p
  let HG := G.mapHomologicalComplex (.down ℕ) ⋙ H p
  let cF := (H p).map (splitMappedHomologyRowNatIso P F s i).hom
  let cG := (H p).map (splitMappedHomologyRowNatIso P G s i).hom
  have hrow := congrArg (fun f => homologyMap f p)
    (splitMappedHomologyRowNatIso_coefficient α s i)
  simp only [homologyMap_comp] at hrow
  have hcast := η.naturality e.inv
  have hnative : η.app R.complex ≫ (R.isoLeftDerivedObj G p).inv =
      (R.isoLeftDerivedObj F p).inv ≫ (NatTrans.leftDerived α p).app X := by
    rw [ProjectiveResolution.leftDerived_app_eq α R p]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  calc
    _ = cF ≫ η.app ((rowC i).obj P) ≫ HG.map e.inv ≫
        (R.isoLeftDerivedObj G p).inv := by
      simpa only [splitMappedHomologyRowNatDerivedIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] using
        congrArg (fun f => f ≫ HG.map e.inv ≫ (R.isoLeftDerivedObj G p).inv) hrow
    _ = cF ≫ HF.map e.inv ≫ η.app R.complex ≫ (R.isoLeftDerivedObj G p).inv := by
      simpa only [Category.assoc] using
        congrArg (fun f => cF ≫ f ≫ (R.isoLeftDerivedObj G p).inv) hcast.symm
    _ = cF ≫ HF.map e.inv ≫ (R.isoLeftDerivedObj F p).inv ≫
        (NatTrans.leftDerived α p).app X := by
      simpa only [Category.assoc] using
        congrArg (fun f => cF ≫ HF.map e.inv ≫ f) hnative
    _ = _ := by
      simp only [splitMappedHomologyRowNatDerivedIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]

/-- A map of the actual row resolutions induces the native derived morphism. The hypothesis
is its original degree-zero augmentation equation, rather than a reader compatibility square. -/
@[reassoc]
theorem splitMappedHomologyRowNatDerivedIso_naturality
    (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))
    (t : ∀ r : ℕ, Splitting (P'.flip.X (r : ℤ))) (φ : P ⟶ P') (i : ℤ)
    {X Y : C} (R : ProjectiveResolution X) (R' : ProjectiveResolution Y)
    (hR : R.complex = (rowC i).obj P) (hR' : R'.complex = (rowC i).obj P')
    (f : X ⟶ Y)
    (hπ : ((eqToIso hR).hom ≫ (rowC i).map φ ≫ (eqToIso hR').inv).f 0 ≫ R'.π.f 0 =
      R.π.f 0 ≫ f) (p : ℕ) :
    homologyMap ((rowD i).map (F₂.map φ)) p ≫
        (splitMappedHomologyRowNatDerivedIso F t i R' hR' p).hom =
      (splitMappedHomologyRowNatDerivedIso F s i R hR p).hom ≫
        (F.leftDerived p).map f := by
  let e : R.complex ≅ (rowC i).obj P := eqToIso hR
  let e' : R'.complex ≅ (rowC i).obj P' := eqToIso hR'
  let ψ := e.hom ≫ (rowC i).map φ ≫ e'.inv
  let HF := F.mapHomologicalComplex (.down ℕ) ⋙ H p
  let cF := (H p).map (splitMappedHomologyRowNatIso P F s i).hom
  have hrow := congrArg (fun f => homologyMap f p)
    (splitMappedHomologyRowNatIso_naturality F s t φ i)
  simp only [homologyMap_comp] at hrow
  have hψ : HF.map ((rowC i).map φ) ≫ HF.map e'.inv =
      HF.map e.inv ≫ HF.map ψ := by
    have h : e.inv ≫ ψ = (rowC i).map φ ≫ e'.inv := by
      simp only [ψ, Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Functor.map_comp] using (congrArg HF.map h).symm
  have hnative := ProjectiveResolution.isoLeftDerivedObj_inv_naturality
    f R R' ψ hπ F p
  calc
    _ = cF ≫ HF.map ((rowC i).map φ) ≫ HF.map e'.inv ≫
        (R'.isoLeftDerivedObj F p).inv := by
      simpa only [splitMappedHomologyRowNatDerivedIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] using
        congrArg (fun g => g ≫ HF.map e'.inv ≫ (R'.isoLeftDerivedObj F p).inv) hrow
    _ = cF ≫ HF.map e.inv ≫ HF.map ψ ≫ (R'.isoLeftDerivedObj F p).inv := by
      simpa only [Category.assoc] using
        congrArg (fun g => cF ≫ g ≫ (R'.isoLeftDerivedObj F p).inv) hψ
    _ = cF ≫ HF.map e.inv ≫ (R.isoLeftDerivedObj F p).inv ≫
        (F.leftDerived p).map f := by
      simpa only [Category.assoc] using
        congrArg (fun g => cF ≫ HF.map e.inv ≫ g) hnative.symm
    _ = _ := by
      simp only [splitMappedHomologyRowNatDerivedIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]

end Derived

end HomologicalComplex₂
