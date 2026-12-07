/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.UnopHomologyNaturality

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.FiveTerm
public import MathlibExt.CategoryTheory.Abelian.Grothendieck.CoefficientMaps
public import MathlibExt.Algebra.Homology.PartialTotalFiveTermNaturality

/-!
# Ordinary coefficient squares for the Grothendieck edges

The second-page maps are ordinary iterated right-derived maps. The endpoint
map is the ordinary composite-derived map under the acyclic-column
comparison. Derived degree-zero units and the natural partial-total
five-term maps therefore prove the coefficient squares for all four
ordinary maps in the Grothendieck five-term sequence.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  {X Y : A}

/-- The ordinary endpoint map comes from the same completed Cartan–Eilenberg filtration. -/
def cartanEilenbergEndpointMap (f : X ⟶ Y) (n : ℕ) :
    unop ((coefficientBicomplex F G X).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ))) ⟶
      unop ((coefficientBicomplex F G Y).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ))) :=
  (partialTotalEndpointMap (coefficientBicomplexMap F G f) n).unop

/-- Under the actual abutment coordinate, the endpoint map is ordinary composite derivation. -/
@[reassoc]
lemma cartanEilenbergEndpointIso_naturality (hFG : InjectivesAreOuterAcyclic F G)
    (f : X ⟶ Y) (n : ℕ) :
    cartanEilenbergEndpointMap F G f n ≫ (cartanEilenbergEndpointIso F G hFG Y n).hom =
      (cartanEilenbergEndpointIso F G hFG X n).hom ≫ ((F ⋙ G).rightDerived n).map f := by
  let eX := (coefficientBicomplex F G X).partialTotalSpectralAbutmentHomologyIso n
  let eY := (coefficientBicomplex F G Y).partialTotalSpectralAbutmentHomologyIso n
  let m := HomologicalComplex.homologyMap
    (total.map (coefficientBicomplexMap F G f) (.down ℕ)) n
  let p := partialTotalEndpointMap (coefficientBicomplexMap F G f) n
  have h := partialTotalSpectralAbutmentHomologyIso_naturality
    (coefficientBicomplexMap F G f) n
  have hi : m ≫ eX.inv = eY.inv ≫ p := by
    apply (cancel_epi eY.hom).1
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu := congrArg Quiver.Hom.unop hi
  simp only [unop_comp] at hu
  let aX := eX.unop.symm
  let aY := eY.unop.symm
  let bX := (((coefficientBicomplex F G X).total (.down ℕ)).homologyUnop n).symm
  let bY := (((coefficientBicomplex F G Y).total (.down ℕ)).homologyUnop n).symm
  let cX := cartanEilenbergAbutmentIso F G hFG X n
  let cY := cartanEilenbergAbutmentIso F G hFG Y n
  let t := HomologicalComplex.homologyMap (cartanEilenbergTotalMap F G f) n
  let d := ((F ⋙ G).rightDerived n).map f
  have hH := HomologicalComplex.homologyUnop_hom_naturality
    (total.map (coefficientBicomplexMap F G f) (.down ℕ)) n
  have hb : m.unop ≫ bY.hom = bX.hom ≫ t := by
    apply (cancel_epi bX.inv).1
    rw [← Category.assoc, ← hH, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have s₁ : CommSq aX.hom (cartanEilenbergEndpointMap F G f n) m.unop aY.hom := ⟨hu⟩
  have s₂ : CommSq bX.hom m.unop t bY.hom := ⟨hb.symm⟩
  have s₃ : CommSq cX.hom t d cY.hom :=
    ⟨(cartanEilenbergAbutmentIso_naturality F G hFG f n).symm⟩
  simpa only [cartanEilenbergEndpointIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The horizontal-axis coordinate preserves the ordinary map on `F(X)`. -/
@[reassoc]
lemma cartanEilenbergHorizontalAxisIso_naturality (f : X ⟶ Y) (n : ℕ) :
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (n, 0) ≫
        (cartanEilenbergHorizontalAxisIso F G Y n).hom =
      (cartanEilenbergHorizontalAxisIso F G X n).hom ≫ (G.rightDerived n).map (F.map f) := by
  let aX := cartanEilenbergSecondPageIso F G X n 0
  let aY := cartanEilenbergSecondPageIso F G Y n 0
  let bX := (G.rightDerived n).mapIso (F.rightDerivedZeroIsoSelf.app X)
  let bY := (G.rightDerived n).mapIso (F.rightDerivedZeroIsoSelf.app Y)
  let p := ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (n, 0)
  let m := (G.rightDerived n).map ((F.rightDerived 0).map f)
  let d := (G.rightDerived n).map (F.map f)
  have h := congrArg (G.rightDerived n).map (F.rightDerivedZeroIsoSelf.hom.naturality f)
  simp only [Functor.map_comp] at h
  have s₁ : CommSq aX.hom p m aY.hom :=
    ⟨(cartanEilenbergSecondPageIso_naturality F G f n 0).symm⟩
  have s₂ : CommSq bX.hom m d bY.hom := ⟨h.symm⟩
  simpa only [cartanEilenbergHorizontalAxisIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp s₂).w.symm

/-- The vertical-axis coordinate preserves the ordinary map on `R¹F(X)`. -/
@[reassoc]
lemma cartanEilenbergVerticalAxisIso_naturality (f : X ⟶ Y) :
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (0, 1) ≫
        (cartanEilenbergVerticalAxisIso F G Y).hom =
      (cartanEilenbergVerticalAxisIso F G X).hom ≫ G.map ((F.rightDerived 1).map f) := by
  let aX := cartanEilenbergSecondPageIso F G X 0 1
  let aY := cartanEilenbergSecondPageIso F G Y 0 1
  let bX := G.rightDerivedZeroIsoSelf.app ((F.rightDerived 1).obj X)
  let bY := G.rightDerivedZeroIsoSelf.app ((F.rightDerived 1).obj Y)
  let p := ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (0, 1)
  let m := (G.rightDerived 0).map ((F.rightDerived 1).map f)
  let d := G.map ((F.rightDerived 1).map f)
  have s₁ : CommSq aX.hom p m aY.hom :=
    ⟨(cartanEilenbergSecondPageIso_naturality F G f 0 1).symm⟩
  have s₂ : CommSq bX.hom m d bY.hom :=
    ⟨(G.rightDerivedZeroIsoSelf.hom.naturality ((F.rightDerived 1).map f)).symm⟩
  simpa only [cartanEilenbergVerticalAxisIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp s₂).w.symm

@[reassoc]
private lemma horizontalAxisIso_inv_naturality (f : X ⟶ Y) (n : ℕ) :
    (G.rightDerived n).map (F.map f) ≫ (cartanEilenbergHorizontalAxisIso F G Y n).inv =
      (cartanEilenbergHorizontalAxisIso F G X n).inv ≫
        ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (n, 0) := by
  have h := congrArg (fun a => (cartanEilenbergHorizontalAxisIso F G X n).inv ≫ a ≫
    (cartanEilenbergHorizontalAxisIso F G Y n).inv)
    (cartanEilenbergHorizontalAxisIso_naturality F G f n)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

@[reassoc]
private lemma verticalAxisIso_inv_naturality (f : X ⟶ Y) :
    G.map ((F.rightDerived 1).map f) ≫ (cartanEilenbergVerticalAxisIso F G Y).inv =
      (cartanEilenbergVerticalAxisIso F G X).inv ≫
        ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (0, 1) := by
  have h := congrArg (fun a => (cartanEilenbergVerticalAxisIso F G X).inv ≫ a ≫
    (cartanEilenbergVerticalAxisIso F G Y).inv)
    (cartanEilenbergVerticalAxisIso_naturality F G f)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

@[reassoc]
private lemma endpointIso_inv_naturality (hFG : InjectivesAreOuterAcyclic F G)
    (f : X ⟶ Y) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫ (cartanEilenbergEndpointIso F G hFG Y n).inv =
      (cartanEilenbergEndpointIso F G hFG X n).inv ≫ cartanEilenbergEndpointMap F G f n := by
  have h := congrArg (fun a => (cartanEilenbergEndpointIso F G hFG X n).inv ≫ a ≫
    (cartanEilenbergEndpointIso F G hFG Y n).inv)
    (cartanEilenbergEndpointIso_naturality F G hFG f n)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

@[reassoc]
private lemma rawHorizontalOne_naturality (f : X ⟶ Y) :
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (1, 0) ≫
        (coefficientBicomplex F G Y).partialTotalFiveTermLast.unop =
      (coefficientBicomplex F G X).partialTotalFiveTermLast.unop ≫
        cartanEilenbergEndpointMap F G f 1 := by
  simpa only [cartanEilenbergSpectralSequenceMap, SpectralSequence.unopSequenceMap_hom_f,
    cartanEilenbergEndpointMap, unop_comp] using
      (congrArg Quiver.Hom.unop
        (partialTotalFiveTermLast_naturality (coefficientBicomplexMap F G f))).symm

@[reassoc]
private lemma rawVerticalOne_naturality (f : X ⟶ Y) :
    cartanEilenbergEndpointMap F G f 1 ≫
        (coefficientBicomplex F G Y).partialTotalFiveTermThird.unop =
      (coefficientBicomplex F G X).partialTotalFiveTermThird.unop ≫
        ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (0, 1) := by
  simpa only [cartanEilenbergSpectralSequenceMap, SpectralSequence.unopSequenceMap_hom_f,
    cartanEilenbergEndpointMap, unop_comp] using
      (congrArg Quiver.Hom.unop
        (partialTotalFiveTermThird_naturality (coefficientBicomplexMap F G f))).symm

@[reassoc]
private lemma rawHorizontalTwo_naturality (f : X ⟶ Y) :
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (2, 0) ≫
        (coefficientBicomplex F G Y).partialTotalFiveTermFirst.unop =
      (coefficientBicomplex F G X).partialTotalFiveTermFirst.unop ≫
        cartanEilenbergEndpointMap F G f 2 := by
  simpa only [cartanEilenbergSpectralSequenceMap, SpectralSequence.unopSequenceMap_hom_f,
    cartanEilenbergEndpointMap, unop_comp] using
      (congrArg Quiver.Hom.unop
        (partialTotalFiveTermFirst_naturality (coefficientBicomplexMap F G f))).symm

/-- The degree-one horizontal edge preserves ordinary derived coefficient maps. -/
@[reassoc]
lemma cartanEilenbergHorizontalEdgeOne_naturality (hFG : InjectivesAreOuterAcyclic F G)
    (f : X ⟶ Y) :
    (G.rightDerived 1).map (F.map f) ≫ cartanEilenbergHorizontalEdgeOne F G hFG Y =
      cartanEilenbergHorizontalEdgeOne F G hFG X ≫ ((F ⋙ G).rightDerived 1).map f := by
  simp only [cartanEilenbergHorizontalEdgeOne, Category.assoc]
  rw [horizontalAxisIso_inv_naturality_assoc, rawHorizontalOne_naturality_assoc,
    cartanEilenbergEndpointIso_naturality]
  simp only [Category.assoc]

/-- The degree-one vertical edge preserves ordinary derived coefficient maps. -/
@[reassoc]
lemma cartanEilenbergVerticalEdgeOne_naturality (hFG : InjectivesAreOuterAcyclic F G)
    (f : X ⟶ Y) :
    ((F ⋙ G).rightDerived 1).map f ≫ cartanEilenbergVerticalEdgeOne F G hFG Y =
      cartanEilenbergVerticalEdgeOne F G hFG X ≫ G.map ((F.rightDerived 1).map f) := by
  simp only [cartanEilenbergVerticalEdgeOne, Category.assoc]
  rw [endpointIso_inv_naturality_assoc, rawVerticalOne_naturality_assoc,
    cartanEilenbergVerticalAxisIso_naturality]
  simp only [Category.assoc]

/-- The ordinary transgression preserves ordinary derived coefficient maps. -/
@[reassoc]
lemma cartanEilenbergTransgression_naturality (f : X ⟶ Y) :
    G.map ((F.rightDerived 1).map f) ≫ cartanEilenbergTransgression F G Y =
      cartanEilenbergTransgression F G X ≫ (G.rightDerived 2).map (F.map f) := by
  simp only [cartanEilenbergTransgression, Category.assoc]
  rw [verticalAxisIso_inv_naturality_assoc,
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).comm_assoc,
    cartanEilenbergHorizontalAxisIso_naturality]
  simp only [Category.assoc]

/-- The degree-two horizontal edge preserves ordinary derived coefficient maps. -/
@[reassoc]
lemma cartanEilenbergHorizontalEdgeTwo_naturality (hFG : InjectivesAreOuterAcyclic F G)
    (f : X ⟶ Y) :
    (G.rightDerived 2).map (F.map f) ≫ cartanEilenbergHorizontalEdgeTwo F G hFG Y =
      cartanEilenbergHorizontalEdgeTwo F G hFG X ≫ ((F ⋙ G).rightDerived 2).map f := by
  simp only [cartanEilenbergHorizontalEdgeTwo, Category.assoc]
  rw [horizontalAxisIso_inv_naturality_assoc, rawHorizontalTwo_naturality_assoc,
    cartanEilenbergEndpointIso_naturality]
  simp only [Category.assoc]

/-- The map of ordinary five-term sequences has the five standard derived coefficient maps. -/
def cartanEilenbergFiveTermMap (hFG : InjectivesAreOuterAcyclic F G) (f : X ⟶ Y) :
    cartanEilenbergFiveTerm F G hFG X ⟶ cartanEilenbergFiveTerm F G hFG Y :=
  homMk₄ ((G.rightDerived 1).map (F.map f)) (((F ⋙ G).rightDerived 1).map f)
    (G.map ((F.rightDerived 1).map f)) ((G.rightDerived 2).map (F.map f))
    (((F ⋙ G).rightDerived 2).map f)
    (cartanEilenbergHorizontalEdgeOne_naturality F G hFG f).symm
    (cartanEilenbergVerticalEdgeOne_naturality F G hFG f).symm
    (cartanEilenbergTransgression_naturality F G f).symm
    (cartanEilenbergHorizontalEdgeTwo_naturality F G hFG f).symm

end CategoryTheory.Grothendieck
