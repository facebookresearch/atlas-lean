/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.SuppliedModels

/-!
# Comparison maps of supplied Grothendieck models

An augmentation-compatible map of injective resolutions is reversed before
comparing the actual Cartan–Eilenberg resolutions. Its bicomplex map induces
the native filtered-total and spectral-sequence maps. Their second-page and
abutment coordinates preserve the ordinary derived coefficient maps.

The native supplied-resolution comparisons therefore determine the maps
without imposing a page or abutment isomorphism as a hypothesis.
-/

@[expose] public noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace CategoryTheory.Grothendieck.SuppliedModel

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  {F : C ⥤ D} [F.Additive] (G : D ⥤ E) [G.Additive]
  {X Y : C} {M : SuppliedModel F X} {N : SuppliedModel F Y} {f : X ⟶ Y}

/-- An actual injective-resolution map and a strict Cartan–Eilenberg comparison over its opposite. -/
structure Hom (M : SuppliedModel F X) (N : SuppliedModel F Y) (f : X ⟶ Y) where
  /-- The original augmentation-compatible coefficient lift. -/
  resolutionHom : InjectiveResolution.Hom M.I N.I f
  /-- The reversed strict comparison of the two Cartan–Eilenberg resolutions. -/
  ceHom : HomologicalComplex.CartanEilenbergResolution.Hom N.P M.P
    (oppositeResolutionInputMap F resolutionHom)

namespace Hom

/-- Native injective and horseshoe comparison theorems supply a comparison over every coefficient map. -/
def choose (M : SuppliedModel F X) (N : SuppliedModel F Y) (f : X ⟶ Y) : Hom M N f := by
  let φ : InjectiveResolution.Hom M.I N.I f := {
    hom := InjectiveResolution.desc f N.I M.I
    ι_f_zero_comp_hom_f_zero := by
      simpa only [CochainComplex.single₀_map_f_zero] using
        InjectiveResolution.desc_commutes_zero f N.I M.I }
  exact ⟨φ, (HomologicalComplex.CartanEilenbergResolution.nonempty_hom N.P M.P
    (oppositeResolutionInputMap F φ)).some⟩

variable (φ : Hom M N f)

/-- The actual coefficient map in both directions of the opposite bicomplex. -/
def bicomplexMap : N.bicomplex G ⟶ M.bicomplex G :=
  ((G.op.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map φ.ceHom.bicomplexHom

/-- The original filtered-total construction supplies the homological sequence map. -/
def homologicalSequenceMap : N.homologicalSequence G ⟶ M.homologicalSequence G :=
  partialTotalSpectralSequenceMap (φ.bicomplexMap G)

/-- The native comparison, unopped and restricted to the ordinary second starting page. -/
def sequenceMap : M.sequence G ⟶ N.sequence G :=
  SpectralSequence.fromPageMap (SpectralSequence.unopSequenceMap (φ.homologicalSequenceMap G))
    2 (by decide)

/-- The coefficient map of the same native totals. -/
def totalMap : M.total G ⟶ N.total G :=
  (HomologicalComplex.unopFunctor E (.down ℕ)).map (total.map (φ.bicomplexMap G) (.down ℕ)).op

/-- The coefficient map of the native endpoint homology objects. -/
def endpointMap (n : ℕ) :
    unop ((M.bicomplex G).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ))) ⟶
      unop ((N.bicomplex G).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ))) :=
  (partialTotalEndpointMap (φ.bicomplexMap G) n).unop

/-- The row-homology resolution comparison identifies the actual opposite second-page map. -/
@[reassoc]
lemma secondPageOppIso_naturality (p q : ℕ) :
    ((φ.homologicalSequenceMap G).hom 2).f (p, q) ≫ (M.secondPageOppIso G p q).hom =
      (N.secondPageOppIso G p q).hom ≫ (G.op.leftDerived p).map (((F.rightDerived q).map f).op) := by
  let ρ := φ.ceHom.verticalHomologyResolutionHom q
  let aS := (N.bicomplex G).partialTotalSecondPageVerticalHomologyIso p q
  let aT := (M.bicomplex G).partialTotalSecondPageVerticalHomologyIso p q
  let bS := HomologicalComplex.homologyMapIso
    (verticalHomologyComplexMapFunctorIso N.P.bicomplex q N.P.rowComplexSplitting G.op) p
  let bT := HomologicalComplex.homologyMapIso
    (verticalHomologyComplexMapFunctorIso M.P.bicomplex q M.P.rowComplexSplitting G.op) p
  let cS := ((N.P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj G.op p).symm
  let cT := ((M.P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj G.op p).symm
  let dS := (G.op.leftDerived p).mapIso (oppositeInputHomologyIso F N.I q)
  let dT := (G.op.leftDerived p).mapIso (oppositeInputHomologyIso F M.I q)
  let m := ((φ.homologicalSequenceMap G).hom 2).f (p, q)
  let m₁ := HomologicalComplex.homologyMap (verticalHomologyComplexMap (φ.bicomplexMap G) q) p
  let m₂ := HomologicalComplex.homologyMap ((G.op.mapHomologicalComplex (.down ℕ)).map ρ.hom) p
  let m₃ := (G.op.leftDerived p).map
    (HomologicalComplex.homologyMap (oppositeResolutionInputMap F φ.resolutionHom) q)
  let m₄ := (G.op.leftDerived p).map (((F.rightDerived q).map f).op)
  have h₁ : m ≫ aT.hom = aS.hom ≫ m₁ :=
    partialTotalSecondPageVerticalHomologyIso_naturality (φ.bicomplexMap G) p q
  have h₂ : m₁ ≫ bT.hom = bS.hom ≫ m₂ := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun a => HomologicalComplex.homologyMap a p)
        (verticalHomologyComplexMapFunctorIso_naturality N.P.rowComplexSplitting
          M.P.rowComplexSplitting φ.ceHom.bicomplexHom q G.op)
  have hρ : ρ.hom.f 0 ≫ (M.P.cartanEilenbergVerticalHomologyResolution q).π.f 0 =
      (N.P.cartanEilenbergVerticalHomologyResolution q).π.f 0 ≫
        HomologicalComplex.homologyMap (oppositeResolutionInputMap F φ.resolutionHom) q := by
    simpa only [ChainComplex.single₀_map_f_zero] using ρ.hom_f_zero_comp_π_f_zero
  have h₃ : m₂ ≫ cT.hom = cS.hom ≫ m₃ :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality _
      (N.P.cartanEilenbergVerticalHomologyResolution q)
      (M.P.cartanEilenbergVerticalHomologyResolution q) ρ.hom hρ G.op p).symm
  have h₄ : m₃ ≫ dT.hom = dS.hom ≫ m₄ := by
    simpa only [Functor.map_comp] using congrArg (G.op.leftDerived p).map
      (Grothendieck.oppositeInputHomologyIso_naturality F φ.resolutionHom q)
  have s₁ : CommSq aS.hom m m₁ aT.hom := ⟨h₁.symm⟩
  have s₂ : CommSq bS.hom m₁ m₂ bT.hom := ⟨h₂.symm⟩
  have s₃ : CommSq cS.hom m₂ m₃ cT.hom := ⟨h₃.symm⟩
  have s₄ : CommSq dS.hom m₃ m₄ dT.hom := ⟨h₄.symm⟩
  simpa only [SuppliedModel.secondPageOppIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp s₄))).w.symm

/-- Every supplied comparison has the ordinary iterated derived coefficient map on page two. -/
@[reassoc]
lemma secondPageIso_naturality (p q : ℕ) :
    ((φ.sequenceMap G).hom 2).f (p, q) ≫ (N.secondPageIso G p q).hom =
      (M.secondPageIso G p q).hom ≫ (G.rightDerived p).map ((F.rightDerived q).map f) := by
  let eX := M.secondPageOppIso G p q
  let eY := N.secondPageOppIso G p q
  let m := ((φ.homologicalSequenceMap G).hom 2).f (p, q)
  let n := (G.op.leftDerived p).map (((F.rightDerived q).map f).op)
  have h := φ.secondPageOppIso_naturality G p q
  have hi : n ≫ eX.inv = eY.inv ≫ m := by
    apply (cancel_epi eY.hom).1
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu := congrArg Quiver.Hom.unop hi
  simp only [unop_comp] at hu
  let aX := eX.inv.unop
  let aY := eY.inv.unop
  let bX := (G.rightDerivedOpIsoApp p ((F.rightDerived q).obj X)).inv
  let bY := (G.rightDerivedOpIsoApp p ((F.rightDerived q).obj Y)).inv
  let t := ((φ.sequenceMap G).hom 2).f (p, q)
  let d := (G.rightDerived p).map ((F.rightDerived q).map f)
  have s₁ : CommSq aX t n.unop aY := ⟨hu⟩
  have s₂ : CommSq bX n.unop d bY :=
    ⟨((G.rightDerivedOpIso p).inv.naturality ((F.rightDerived q).map f)).symm⟩
  change t ≫ (aY ≫ bY) = (aX ≫ bX) ≫ d
  exact (s₁.horiz_comp s₂).w.symm

/-- The strict comparison preserves the original mapped total augmentation. -/
@[reassoc]
lemma oppositeAugmentation_naturality :
    total.map (φ.bicomplexMap G) (.down ℕ) ≫ M.oppositeAugmentation G =
      N.oppositeAugmentation G ≫
        (G.op.mapHomologicalComplex (.down ℕ)).map (oppositeResolutionInputMap F φ.resolutionHom) :=
  φ.ceHom.mappedTotalAugmentation_naturality G.op

/-- The same coefficient lift commutes with the cohomological total comparison. -/
@[reassoc]
lemma resolutionComparison_naturality :
    (G.mapHomologicalComplex (.up ℕ)).map (resolutionInputMap F φ.resolutionHom) ≫
        N.resolutionComparison G = M.resolutionComparison G ≫ φ.totalMap G := by
  have h := congrArg (fun a => (HomologicalComplex.unopFunctor E (.down ℕ)).map a.op)
    (φ.oppositeAugmentation_naturality G)
  simp only [op_comp, Functor.map_comp] at h
  have hi : (HomologicalComplex.unopFunctor E (.down ℕ)).map
      (((G.op.mapHomologicalComplex (.down ℕ)).map
        (oppositeResolutionInputMap F φ.resolutionHom)).op) =
      (G.mapHomologicalComplex (.up ℕ)).map (resolutionInputMap F φ.resolutionHom) := by
    ext n
    rfl
  rw [hi] at h
  exact h.symm

variable [PreservesFiniteLimits G]

/-- Any supplied-model total comparison preserves ordinary composite derivation. -/
@[reassoc]
lemma abutmentIso_naturality (hFG : InjectivesAreOuterAcyclic F G) (n : ℕ) :
    HomologicalComplex.homologyMap (φ.totalMap G) n ≫ (N.abutmentIso G hFG n).hom =
      (M.abutmentIso G hFG n).hom ≫ ((F ⋙ G).rightDerived n).map f := by
  letI := M.resolutionComparison_quasiIso G hFG
  letI := N.resolutionComparison_quasiIso G hFG
  let aX := (HomologicalComplex.isoOfQuasiIsoAt (M.resolutionComparison G) n).symm
  let aY := (HomologicalComplex.isoOfQuasiIsoAt (N.resolutionComparison G) n).symm
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)
  let bX := (HomologicalComplex.homologyFunctor E (.up ℕ) n).mapIso (e.app M.I.cocomplex).symm
  let bY := (HomologicalComplex.homologyFunctor E (.up ℕ) n).mapIso (e.app N.I.cocomplex).symm
  let cX := (M.I.isoRightDerivedObj (F ⋙ G) n).symm
  let cY := (N.I.isoRightDerivedObj (F ⋙ G) n).symm
  let t := HomologicalComplex.homologyMap (φ.totalMap G) n
  let m₁ := HomologicalComplex.homologyMap
    ((G.mapHomologicalComplex (.up ℕ)).map (resolutionInputMap F φ.resolutionHom)) n
  let m₂ := HomologicalComplex.homologyMap
    (((F ⋙ G).mapHomologicalComplex (.up ℕ)).map φ.resolutionHom.hom) n
  let d := ((F ⋙ G).rightDerived n).map f
  have hc := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (φ.resolutionComparison_naturality G)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have h₁ : t ≫ aY.hom = aX.hom ≫ m₁ := by
    apply (cancel_epi aX.inv).1
    simp only [Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₂ : m₁ ≫ bY.hom = bX.hom ≫ m₂ := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun a => HomologicalComplex.homologyMap a n) (e.inv.naturality φ.resolutionHom.hom)
  have hφ : M.I.ι.f 0 ≫ φ.resolutionHom.hom.f 0 = f ≫ N.I.ι.f 0 := by
    simpa only [CochainComplex.single₀_map_f_zero] using φ.resolutionHom.ι_f_zero_comp_hom_f_zero
  have h₃ : m₂ ≫ cY.hom = cX.hom ≫ d :=
    (InjectiveResolution.isoRightDerivedObj_inv_naturality f M.I N.I
      φ.resolutionHom.hom hφ (F ⋙ G) n).symm
  have s₁ : CommSq aX.hom t m₁ aY.hom := ⟨h₁.symm⟩
  have s₂ : CommSq bX.hom m₁ m₂ bY.hom := ⟨h₂.symm⟩
  have s₃ : CommSq cX.hom m₂ d cY.hom := ⟨h₃.symm⟩
  simpa only [SuppliedModel.abutmentIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

end Hom

end CategoryTheory.Grothendieck.SuppliedModel
