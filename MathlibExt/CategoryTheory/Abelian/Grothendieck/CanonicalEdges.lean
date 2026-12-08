/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.UnopHomologyNaturality

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.CanonicalMaps

/-!
# Canonical edges of the supplied Grothendieck construction

The computed second-page and composite-abutment coordinates preserve every
supplied resolution comparison. The native finite-filtration edge maps
preserve that same comparison. Comparisons over the identity consequently
show that the ordinary horizontal and vertical edges, transgression and
five-term sequence are independent of both resolution models.

The chosen construction is recovered definitionally and uses the same
native second-page differential and total throughout.
-/

@[expose] public noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Grothendieck.SuppliedModel

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  {F : C ⥤ D} [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  {X Y : C} {M : SuppliedModel F X} {N : SuppliedModel F Y} {f : X ⟶ Y}

namespace Hom

variable (φ : Hom M N f)

/-- The actual endpoint map preserves the ordinary composite-derived coordinate for arbitrary models. -/
@[reassoc]
lemma endpointIso_naturality (hFG : InjectivesAreOuterAcyclic F G) (n : ℕ) :
    φ.endpointMap G n ≫ (N.endpointIso G hFG n).hom =
      (M.endpointIso G hFG n).hom ≫ ((F ⋙ G).rightDerived n).map f := by
  let eX := (M.bicomplex G).partialTotalSpectralAbutmentHomologyIso n
  let eY := (N.bicomplex G).partialTotalSpectralAbutmentHomologyIso n
  let m := HomologicalComplex.homologyMap (total.map (φ.bicomplexMap G) (.down ℕ)) n
  let p := partialTotalEndpointMap (φ.bicomplexMap G) n
  have h := partialTotalSpectralAbutmentHomologyIso_naturality (φ.bicomplexMap G) n
  have hi : m ≫ eX.inv = eY.inv ≫ p := by
    apply (cancel_epi eY.hom).1
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu := congrArg Quiver.Hom.unop hi
  simp only [unop_comp] at hu
  let aX := eX.unop.symm
  let aY := eY.unop.symm
  let bX := (((M.bicomplex G).total (.down ℕ)).homologyUnop n).symm
  let bY := (((N.bicomplex G).total (.down ℕ)).homologyUnop n).symm
  let cX := M.abutmentIso G hFG n
  let cY := N.abutmentIso G hFG n
  let t := HomologicalComplex.homologyMap (φ.totalMap G) n
  let d := ((F ⋙ G).rightDerived n).map f
  have hH := HomologicalComplex.homologyUnop_hom_naturality
    (total.map (φ.bicomplexMap G) (.down ℕ)) n
  have hb : m.unop ≫ bY.hom = bX.hom ≫ t := by
    apply (cancel_epi bX.inv).1
    rw [← Category.assoc, ← hH, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have s₁ : CommSq aX.hom (φ.endpointMap G n) m.unop aY.hom := ⟨hu⟩
  have s₂ : CommSq bX.hom m.unop t bY.hom := ⟨hb.symm⟩
  have s₃ : CommSq cX.hom t d cY.hom := ⟨(φ.abutmentIso_naturality G hFG n).symm⟩
  simpa only [SuppliedModel.endpointIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The horizontal degree-zero unit preserves any supplied comparison. -/
@[reassoc]
lemma horizontalAxisIso_naturality (n : ℕ) :
    ((φ.sequenceMap G).hom 2).f (n, 0) ≫ (N.horizontalAxisIso G n).hom =
      (M.horizontalAxisIso G n).hom ≫ (G.rightDerived n).map (F.map f) := by
  have h := congrArg (G.rightDerived n).map (F.rightDerivedZeroIsoSelf.hom.naturality f)
  simp only [Functor.map_comp] at h
  simp only [SuppliedModel.horizontalAxisIso, Iso.trans_hom, Category.assoc]
  rw [φ.secondPageIso_naturality_assoc, h]
  simp only [Category.assoc]

/-- The vertical degree-zero unit preserves any supplied comparison. -/
@[reassoc]
lemma verticalAxisIso_naturality :
    ((φ.sequenceMap G).hom 2).f (0, 1) ≫ (N.verticalAxisIso G).hom =
      (M.verticalAxisIso G).hom ≫ G.map ((F.rightDerived 1).map f) := by
  simp only [SuppliedModel.verticalAxisIso, Iso.trans_hom, Category.assoc]
  rw [φ.secondPageIso_naturality_assoc,
    G.rightDerivedZeroIsoSelf.hom.naturality ((F.rightDerived 1).map f)]
  simp only [Category.assoc]

@[reassoc]
private lemma horizontalAxis_inv (n : ℕ) :
    (G.rightDerived n).map (F.map f) ≫ (N.horizontalAxisIso G n).inv =
      (M.horizontalAxisIso G n).inv ≫ ((φ.sequenceMap G).hom 2).f (n, 0) := by
  have h := congrArg (fun a => (M.horizontalAxisIso G n).inv ≫ a ≫ (N.horizontalAxisIso G n).inv)
    (φ.horizontalAxisIso_naturality G n)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using h.symm

@[reassoc]
private lemma verticalAxis_inv :
    G.map ((F.rightDerived 1).map f) ≫ (N.verticalAxisIso G).inv =
      (M.verticalAxisIso G).inv ≫ ((φ.sequenceMap G).hom 2).f (0, 1) := by
  have h := congrArg (fun a => (M.verticalAxisIso G).inv ≫ a ≫ (N.verticalAxisIso G).inv)
    (φ.verticalAxisIso_naturality G)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using h.symm

@[reassoc]
private lemma endpoint_inv (hFG : InjectivesAreOuterAcyclic F G) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫ (N.endpointIso G hFG n).inv =
      (M.endpointIso G hFG n).inv ≫ φ.endpointMap G n := by
  have h := congrArg (fun a => (M.endpointIso G hFG n).inv ≫ a ≫ (N.endpointIso G hFG n).inv)
    (φ.endpointIso_naturality G hFG n)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using h.symm

@[reassoc]
private lemma horizontalOne_raw :
    ((φ.sequenceMap G).hom 2).f (1, 0) ≫ (N.bicomplex G).partialTotalFiveTermLast.unop =
      (M.bicomplex G).partialTotalFiveTermLast.unop ≫ φ.endpointMap G 1 := by
  simpa only [sequenceMap, homologicalSequenceMap, SpectralSequence.fromPageMap_hom,
    SpectralSequence.unopSequenceMap_hom_f, endpointMap, unop_comp] using
      (congrArg Quiver.Hom.unop (partialTotalFiveTermLast_naturality (φ.bicomplexMap G))).symm

@[reassoc]
private lemma verticalOne_raw :
    φ.endpointMap G 1 ≫ (N.bicomplex G).partialTotalFiveTermThird.unop =
      (M.bicomplex G).partialTotalFiveTermThird.unop ≫ ((φ.sequenceMap G).hom 2).f (0, 1) := by
  simpa only [sequenceMap, homologicalSequenceMap, SpectralSequence.fromPageMap_hom,
    SpectralSequence.unopSequenceMap_hom_f, endpointMap, unop_comp] using
      (congrArg Quiver.Hom.unop (partialTotalFiveTermThird_naturality (φ.bicomplexMap G))).symm

@[reassoc]
private lemma horizontalTwo_raw :
    ((φ.sequenceMap G).hom 2).f (2, 0) ≫ (N.bicomplex G).partialTotalFiveTermFirst.unop =
      (M.bicomplex G).partialTotalFiveTermFirst.unop ≫ φ.endpointMap G 2 := by
  simpa only [sequenceMap, homologicalSequenceMap, SpectralSequence.fromPageMap_hom,
    SpectralSequence.unopSequenceMap_hom_f, endpointMap, unop_comp] using
      (congrArg Quiver.Hom.unop (partialTotalFiveTermFirst_naturality (φ.bicomplexMap G))).symm

/-- The horizontal degree-one edge preserves arbitrary actual model comparisons. -/
@[reassoc]
lemma horizontalEdgeOne_naturality (hFG : InjectivesAreOuterAcyclic F G) :
    (G.rightDerived 1).map (F.map f) ≫ N.horizontalEdgeOne G hFG =
      M.horizontalEdgeOne G hFG ≫ ((F ⋙ G).rightDerived 1).map f := by
  simp only [SuppliedModel.horizontalEdgeOne, Category.assoc]
  rw [φ.horizontalAxis_inv_assoc, φ.horizontalOne_raw_assoc, φ.endpointIso_naturality]
  simp only [Category.assoc]

/-- The vertical degree-one edge preserves arbitrary actual model comparisons. -/
@[reassoc]
lemma verticalEdgeOne_naturality (hFG : InjectivesAreOuterAcyclic F G) :
    ((F ⋙ G).rightDerived 1).map f ≫ N.verticalEdgeOne G hFG =
      M.verticalEdgeOne G hFG ≫ G.map ((F.rightDerived 1).map f) := by
  simp only [SuppliedModel.verticalEdgeOne, Category.assoc]
  rw [φ.endpoint_inv_assoc, φ.verticalOne_raw_assoc, φ.verticalAxisIso_naturality]
  simp only [Category.assoc]

/-- The actual second-page transgression preserves arbitrary actual model comparisons. -/
@[reassoc]
lemma transgression_naturality :
    G.map ((F.rightDerived 1).map f) ≫ N.transgression G =
      M.transgression G ≫ (G.rightDerived 2).map (F.map f) := by
  simp only [SuppliedModel.transgression, Category.assoc]
  rw [φ.verticalAxis_inv_assoc, ((φ.sequenceMap G).hom 2).comm_assoc,
    φ.horizontalAxisIso_naturality]
  simp only [Category.assoc]

/-- The horizontal degree-two edge preserves arbitrary actual model comparisons. -/
@[reassoc]
lemma horizontalEdgeTwo_naturality (hFG : InjectivesAreOuterAcyclic F G) :
    (G.rightDerived 2).map (F.map f) ≫ N.horizontalEdgeTwo G hFG =
      M.horizontalEdgeTwo G hFG ≫ ((F ⋙ G).rightDerived 2).map f := by
  simp only [SuppliedModel.horizontalEdgeTwo, Category.assoc]
  rw [φ.horizontalAxis_inv_assoc, φ.horizontalTwo_raw_assoc, φ.endpointIso_naturality]
  simp only [Category.assoc]

end Hom

/-- The ordinary horizontal degree-one edge is independent of both supplied resolutions. -/
lemma horizontalEdgeOne_eq {X : C} (M N : SuppliedModel F X) (hFG : InjectivesAreOuterAcyclic F G) :
    M.horizontalEdgeOne G hFG = N.horizontalEdgeOne G hFG := by
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    ((Hom.choose M N (𝟙 X)).horizontalEdgeOne_naturality G hFG).symm

/-- The ordinary vertical degree-one edge is independent of both supplied resolutions. -/
lemma verticalEdgeOne_eq {X : C} (M N : SuppliedModel F X) (hFG : InjectivesAreOuterAcyclic F G) :
    M.verticalEdgeOne G hFG = N.verticalEdgeOne G hFG := by
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    ((Hom.choose M N (𝟙 X)).verticalEdgeOne_naturality G hFG).symm

/-- The actual ordinary transgression is independent of both supplied resolutions. -/
lemma transgression_eq {X : C} (M N : SuppliedModel F X) : M.transgression G = N.transgression G := by
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    ((Hom.choose M N (𝟙 X)).transgression_naturality G).symm

/-- The ordinary horizontal degree-two edge is independent of both supplied resolutions. -/
lemma horizontalEdgeTwo_eq {X : C} (M N : SuppliedModel F X) (hFG : InjectivesAreOuterAcyclic F G) :
    M.horizontalEdgeTwo G hFG = N.horizontalEdgeTwo G hFG := by
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    ((Hom.choose M N (𝟙 X)).horizontalEdgeTwo_naturality G hFG).symm

/-- The whole ordinary five-term sequence is independent of both supplied resolutions. -/
lemma fiveTerm_eq {X : C} (M N : SuppliedModel F X) (hFG : InjectivesAreOuterAcyclic F G) :
    M.fiveTerm G hFG = N.fiveTerm G hFG := by
  simp only [SuppliedModel.fiveTerm, horizontalEdgeOne_eq G M N hFG,
    verticalEdgeOne_eq G M N hFG, transgression_eq G M N, horizontalEdgeTwo_eq G M N hFG]

end CategoryTheory.Grothendieck.SuppliedModel

namespace CategoryTheory.Grothendieck

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- The supplied-model horizontal degree-one edge recovers the original chosen construction. -/
lemma chosenSuppliedModel_horizontalEdgeOne (hFG : InjectivesAreOuterAcyclic F G) (X : C) :
    (chosenSuppliedModel F X).horizontalEdgeOne G hFG = cartanEilenbergHorizontalEdgeOne F G hFG X := rfl

/-- The supplied-model vertical edge recovers the original chosen construction. -/
lemma chosenSuppliedModel_verticalEdgeOne (hFG : InjectivesAreOuterAcyclic F G) (X : C) :
    (chosenSuppliedModel F X).verticalEdgeOne G hFG = cartanEilenbergVerticalEdgeOne F G hFG X := rfl

/-- The supplied-model transgression is the original chosen page-two differential. -/
lemma chosenSuppliedModel_transgression (X : C) :
    (chosenSuppliedModel F X).transgression G = cartanEilenbergTransgression F G X := rfl

/-- The supplied-model horizontal degree-two edge recovers the original chosen construction. -/
lemma chosenSuppliedModel_horizontalEdgeTwo (hFG : InjectivesAreOuterAcyclic F G) (X : C) :
    (chosenSuppliedModel F X).horizontalEdgeTwo G hFG = cartanEilenbergHorizontalEdgeTwo F G hFG X := rfl

/-- Every supplied model has the same exact five-term sequence as the actual chosen construction. -/
theorem suppliedModel_fiveTerm_exact (hFG : InjectivesAreOuterAcyclic F G) {X : C}
    (M : SuppliedModel F X) : (M.fiveTerm G hFG).Exact := by
  rw [SuppliedModel.fiveTerm_eq G M (chosenSuppliedModel F X) hFG]
  exact cartanEilenbergFiveTerm_exact F G hFG X

end CategoryTheory.Grothendieck
