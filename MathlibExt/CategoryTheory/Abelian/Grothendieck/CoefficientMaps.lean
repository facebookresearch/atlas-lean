/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.ColumnCollapse
public import MathlibExt.Algebra.Homology.CartanEilenberg.Comparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyNaturality
public import MathlibExt.Algebra.Homology.CartanEilenberg.MappedAugmentationNaturality
public import MathlibExt.Algebra.Homology.PartialTotalSecondPageNaturality

/-!
# Coefficient maps of the Cartan–Eilenberg Grothendieck model

A coefficient map is lifted to the chosen injective resolutions, mapped
by `F`, and reversed before comparing the projective Cartan–Eilenberg
models. Their strict comparison maps both component directions. Applying
`G.op`, totalizing and taking unop gives the coefficient map of totals.

The comparison of Cartan–Eilenberg models is chosen using the existing
endpoint lifts and two strict horseshoe comparisons. Its endpoint data
retain the original map on boundaries and homology.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
  {X Y : A}

/-- The lift of a coefficient map to the native chosen injective resolutions. -/
def coefficientResolutionLift (f : X ⟶ Y) :
    InjectiveResolution.Hom (injectiveResolution X) (injectiveResolution Y) f where
  hom := InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)
  ι_f_zero_comp_hom_f_zero :=
    (InjectiveResolution.desc_commutes_zero f (injectiveResolution Y)
      (injectiveResolution X)).trans
        (congrArg (fun a => a ≫ (injectiveResolution Y).ι.f 0)
          (CochainComplex.single₀_map_f_zero f).symm)

/-- The map of the opposite inner derived complexes. -/
def oppositeCoefficientInputMap (f : X ⟶ Y) :
    oppositeResolutionInput F (injectiveResolution Y) ⟶
      oppositeResolutionInput F (injectiveResolution X) :=
  oppositeResolutionInputMap F (coefficientResolutionLift f)

/-- A strict Cartan–Eilenberg comparison over the opposite input map. -/
def coefficientCartanEilenbergComparison (f : X ⟶ Y) :
    HomologicalComplex.CartanEilenbergResolution.Hom
      (cartanEilenbergModel F Y) (cartanEilenbergModel F X)
      (oppositeCoefficientInputMap F f) :=
  (HomologicalComplex.CartanEilenbergResolution.nonempty_hom
    (cartanEilenbergModel F Y) (cartanEilenbergModel F X)
    (oppositeCoefficientInputMap F f)).some

/-- The strict map of coefficient bicomplexes in the opposite category. -/
def coefficientBicomplexMap (f : X ⟶ Y) :
    coefficientBicomplex F G Y ⟶ coefficientBicomplex F G X :=
  ((G.op.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
    (coefficientCartanEilenbergComparison F f).bicomplexHom

/-- The coefficient map obtained from the same native totalization. -/
def cartanEilenbergTotalMap (f : X ⟶ Y) :
    cartanEilenbergTotal F G X ⟶ cartanEilenbergTotal F G Y :=
  (HomologicalComplex.unopFunctor C (.down ℕ)).map
    (HomologicalComplex₂.total.map (coefficientBicomplexMap F G f) (.down ℕ)).op

/-- The chosen strict comparison preserves the mapped chain augmentation. -/
@[reassoc]
lemma cartanEilenbergOppositeAugmentation_naturality (f : X ⟶ Y) :
    HomologicalComplex₂.total.map (coefficientBicomplexMap F G f) (.down ℕ) ≫
        cartanEilenbergOppositeAugmentation F G X =
      cartanEilenbergOppositeAugmentation F G Y ≫
        (G.op.mapHomologicalComplex (.down ℕ)).map (oppositeCoefficientInputMap F f) :=
  (coefficientCartanEilenbergComparison F f).mappedTotalAugmentation_naturality G.op

/-- The composite resolution comparison preserves the original coefficient lift. -/
@[reassoc]
lemma cartanEilenbergResolutionComparison_naturality (f : X ⟶ Y) :
    (G.mapHomologicalComplex (.up ℕ)).map
        (resolutionInputMap F (coefficientResolutionLift f)) ≫
        cartanEilenbergResolutionComparison F G Y =
      cartanEilenbergResolutionComparison F G X ≫ cartanEilenbergTotalMap F G f := by
  have h := congrArg (fun a => (HomologicalComplex.unopFunctor C (.down ℕ)).map a.op)
    (cartanEilenbergOppositeAugmentation_naturality F G f)
  simp only [op_comp, Functor.map_comp] at h
  have hi :
      (HomologicalComplex.unopFunctor C (.down ℕ)).map
          (((G.op.mapHomologicalComplex (.down ℕ)).map
            (oppositeCoefficientInputMap F f)).op) =
        (G.mapHomologicalComplex (.up ℕ)).map
          (resolutionInputMap F (coefficientResolutionLift f)) := by
    ext n
    rfl
  rw [hi] at h
  exact h.symm

/-- The ordinary composite abutment comparison preserves every coefficient map. -/
@[reassoc]
lemma cartanEilenbergAbutmentIso_naturality [PreservesFiniteLimits G]
    (hFG : InjectivesAreOuterAcyclic F G) (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap (cartanEilenbergTotalMap F G f) n ≫
        (cartanEilenbergAbutmentIso F G hFG Y n).hom =
      (cartanEilenbergAbutmentIso F G hFG X n).hom ≫ ((F ⋙ G).rightDerived n).map f := by
  letI := cartanEilenbergResolutionComparison_quasiIso F G hFG X
  letI := cartanEilenbergResolutionComparison_quasiIso F G hFG Y
  let aX := (HomologicalComplex.isoOfQuasiIsoAt
    (cartanEilenbergResolutionComparison F G X) n).symm
  let aY := (HomologicalComplex.isoOfQuasiIsoAt
    (cartanEilenbergResolutionComparison F G Y) n).symm
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)
  let bX := (HomologicalComplex.homologyFunctor C (.up ℕ) n).mapIso
    (e.app (injectiveResolution X).cocomplex).symm
  let bY := (HomologicalComplex.homologyFunctor C (.up ℕ) n).mapIso
    (e.app (injectiveResolution Y).cocomplex).symm
  let cX := ((injectiveResolution X).isoRightDerivedObj (F ⋙ G) n).symm
  let cY := ((injectiveResolution Y).isoRightDerivedObj (F ⋙ G) n).symm
  let t := HomologicalComplex.homologyMap (cartanEilenbergTotalMap F G f) n
  let m₁ := HomologicalComplex.homologyMap
    ((G.mapHomologicalComplex (.up ℕ)).map
      (resolutionInputMap F (coefficientResolutionLift f))) n
  let m₂ := HomologicalComplex.homologyMap
    (((F ⋙ G).mapHomologicalComplex (.up ℕ)).map (coefficientResolutionLift f).hom) n
  let d := ((F ⋙ G).rightDerived n).map f
  have hc := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (cartanEilenbergResolutionComparison_naturality F G f)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have h₁ : t ≫ aY.hom = aX.hom ≫ m₁ := by
    apply (cancel_epi aX.inv).1
    simp only [Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₂ : m₁ ≫ bY.hom = bX.hom ≫ m₂ := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun a => HomologicalComplex.homologyMap a n)
        (e.inv.naturality (coefficientResolutionLift f).hom)
  have hφ : (injectiveResolution X).ι.f 0 ≫ (coefficientResolutionLift f).hom.f 0 =
      f ≫ (injectiveResolution Y).ι.f 0 := by
    simpa only [CochainComplex.single₀_map_f_zero] using
      (coefficientResolutionLift f).ι_f_zero_comp_hom_f_zero
  have h₃ : m₂ ≫ cY.hom = cX.hom ≫ d :=
    (InjectiveResolution.isoRightDerivedObj_inv_naturality f
      (injectiveResolution X) (injectiveResolution Y) (coefficientResolutionLift f).hom
      hφ (F ⋙ G) n).symm
  have s₁ : CommSq aX.hom t m₁ aY.hom := ⟨h₁.symm⟩
  have s₂ : CommSq bX.hom m₁ m₂ bY.hom := ⟨h₂.symm⟩
  have s₃ : CommSq cX.hom m₂ d cY.hom := ⟨h₃.symm⟩
  simpa only [cartanEilenbergAbutmentIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The coefficient map on the spectral sequence induced by the same strict comparison. -/
def cartanEilenbergSpectralSequenceMap (f : X ⟶ Y) :
    cartanEilenbergSpectralSequence F G X ⟶ cartanEilenbergSpectralSequence F G Y :=
  CategoryTheory.SpectralSequence.unopSequenceMap
    (HomologicalComplex₂.partialTotalSpectralSequenceMap (coefficientBicomplexMap F G f))

/-- The coefficient map on the computed ordinary second-page objects. -/
def cartanEilenbergModelSecondPageMap (f : X ⟶ Y) (p q : ℕ) :
    (G.rightDerived p).obj ((F.rightDerived q).obj X) ⟶
      (G.rightDerived p).obj ((F.rightDerived q).obj Y) :=
  (cartanEilenbergSecondPageIso F G X p q).inv ≫
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (p, q) ≫
      (cartanEilenbergSecondPageIso F G Y p q).hom

/-- Opposite input homology preserves the ordinary inner derived coefficient map. -/
@[reassoc]
lemma oppositeInputHomologyIso_naturality
    {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
    (φ : InjectiveResolution.Hom I J f) (q : ℕ) :
    HomologicalComplex.homologyMap (oppositeResolutionInputMap F φ) q ≫
        (oppositeInputHomologyIso F I q).hom =
      (oppositeInputHomologyIso F J q).hom ≫ ((F.rightDerived q).map f).op := by
  have hφ : I.ι.f 0 ≫ φ.hom.f 0 = f ≫ J.ι.f 0 := by
    simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero
  have h₁ := HomologicalComplex.homologyOp_hom_naturality (resolutionInputMap F φ) q
  have h₂ := congrArg Quiver.Hom.op
    (InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ.hom hφ F q)
  simp only [op_comp] at h₂
  simp only [oppositeInputHomologyIso, Iso.trans_hom]
  rw [← Category.assoc, h₁, Category.assoc, ← h₂]
  simp only [Category.assoc]

/-- The opposite second-page comparison identifies the actual map with the outer
left-derived map of the inner ordinary coefficient map. -/
@[reassoc]
lemma cartanEilenbergSecondPageOppIso_naturality (f : X ⟶ Y) (p q : ℕ) :
    ((HomologicalComplex₂.partialTotalSpectralSequenceMap
        (coefficientBicomplexMap F G f)).hom 2).f (p, q) ≫
        (cartanEilenbergSecondPageOppIso F G X p q).hom =
      (cartanEilenbergSecondPageOppIso F G Y p q).hom ≫
        (G.op.leftDerived p).map (((F.rightDerived q).map f).op) := by
  let P := cartanEilenbergModel F Y
  let Q := cartanEilenbergModel F X
  let φ := coefficientCartanEilenbergComparison F f
  let ρ := φ.verticalHomologyResolutionHom q
  let aS := (coefficientBicomplex F G Y).partialTotalSecondPageVerticalHomologyIso p q
  let aT := (coefficientBicomplex F G X).partialTotalSecondPageVerticalHomologyIso p q
  let bS := HomologicalComplex.homologyMapIso
    (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting G.op) p
  let bT := HomologicalComplex.homologyMapIso
    (verticalHomologyComplexMapFunctorIso Q.bicomplex q Q.rowComplexSplitting G.op) p
  let cS := ((P.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj G.op p).symm
  let cT := ((Q.cartanEilenbergVerticalHomologyResolution q).isoLeftDerivedObj G.op p).symm
  let dS := (G.op.leftDerived p).mapIso (oppositeInputHomologyIso F (injectiveResolution Y) q)
  let dT := (G.op.leftDerived p).mapIso (oppositeInputHomologyIso F (injectiveResolution X) q)
  let m := ((HomologicalComplex₂.partialTotalSpectralSequenceMap
    (coefficientBicomplexMap F G f)).hom 2).f (p, q)
  let m₁ := HomologicalComplex.homologyMap
    (verticalHomologyComplexMap (coefficientBicomplexMap F G f) q) p
  let m₂ := HomologicalComplex.homologyMap
    ((G.op.mapHomologicalComplex (.down ℕ)).map ρ.hom) p
  let m₃ := (G.op.leftDerived p).map
    (HomologicalComplex.homologyMap (oppositeCoefficientInputMap F f) q)
  let m₄ := (G.op.leftDerived p).map (((F.rightDerived q).map f).op)
  have h₁ : m ≫ aT.hom = aS.hom ≫ m₁ :=
    partialTotalSecondPageVerticalHomologyIso_naturality (coefficientBicomplexMap F G f) p q
  have h₂ : m₁ ≫ bT.hom = bS.hom ≫ m₂ := by
    have h := congrArg (fun a => HomologicalComplex.homologyMap a p)
      (verticalHomologyComplexMapFunctorIso_naturality
        P.rowComplexSplitting Q.rowComplexSplitting φ.bicomplexHom q G.op)
    simpa only [HomologicalComplex.homologyMap_comp] using h
  have hρ : ρ.hom.f 0 ≫ (Q.cartanEilenbergVerticalHomologyResolution q).π.f 0 =
      (P.cartanEilenbergVerticalHomologyResolution q).π.f 0 ≫
        HomologicalComplex.homologyMap (oppositeCoefficientInputMap F f) q := by
    simpa only [ChainComplex.single₀_map_f_zero] using ρ.hom_f_zero_comp_π_f_zero
  have h₃ : m₂ ≫ cT.hom = cS.hom ≫ m₃ :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality _
      (P.cartanEilenbergVerticalHomologyResolution q)
      (Q.cartanEilenbergVerticalHomologyResolution q) ρ.hom hρ G.op p).symm
  have h₄ : m₃ ≫ dT.hom = dS.hom ≫ m₄ := by
    simpa only [Functor.map_comp] using
      congrArg (G.op.leftDerived p).map
        (oppositeInputHomologyIso_naturality F (coefficientResolutionLift f) q)
  have s₁ : CommSq aS.hom m m₁ aT.hom := ⟨h₁.symm⟩
  have s₂ : CommSq bS.hom m₁ m₂ bT.hom := ⟨h₂.symm⟩
  have s₃ : CommSq cS.hom m₂ m₃ cT.hom := ⟨h₃.symm⟩
  have s₄ : CommSq dS.hom m₃ m₄ dT.hom := ⟨h₄.symm⟩
  simpa only [cartanEilenbergSecondPageOppIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp s₄))).w.symm

/-- The computed ordinary second-page coordinate preserves the ordinary iterated derived map. -/
@[reassoc]
lemma cartanEilenbergSecondPageIso_naturality (f : X ⟶ Y) (p q : ℕ) :
    ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (p, q) ≫
        (cartanEilenbergSecondPageIso F G Y p q).hom =
      (cartanEilenbergSecondPageIso F G X p q).hom ≫
        (G.rightDerived p).map ((F.rightDerived q).map f) := by
  let eX := cartanEilenbergSecondPageOppIso F G X p q
  let eY := cartanEilenbergSecondPageOppIso F G Y p q
  let m := ((HomologicalComplex₂.partialTotalSpectralSequenceMap
    (coefficientBicomplexMap F G f)).hom 2).f (p, q)
  let n := (G.op.leftDerived p).map (((F.rightDerived q).map f).op)
  have h := cartanEilenbergSecondPageOppIso_naturality F G f p q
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
  let t := ((cartanEilenbergSpectralSequenceMap F G f).hom 2).f (p, q)
  let d := (G.rightDerived p).map ((F.rightDerived q).map f)
  have s₁ : CommSq aX t n.unop aY := ⟨hu⟩
  have s₂ : CommSq bX n.unop d bY :=
    ⟨((G.rightDerivedOpIso p).inv.naturality ((F.rightDerived q).map f)).symm⟩
  change t ≫ (aY ≫ bY) = (aX ≫ bX) ≫ d
  exact (s₁.horiz_comp s₂).w.symm

/-- The chosen Cartan–Eilenberg coefficient map is the ordinary iterated right-derived map. -/
lemma cartanEilenbergModelSecondPageMap_eq (f : X ⟶ Y) (p q : ℕ) :
    cartanEilenbergModelSecondPageMap F G f p q =
      (G.rightDerived p).map ((F.rightDerived q).map f) := by
  simp only [cartanEilenbergModelSecondPageMap, Category.assoc]
  rw [cartanEilenbergSecondPageIso_naturality, Iso.inv_hom_id_assoc]

/-- The page-two coefficient maps commute with the transgression of the same sequence. -/
@[reassoc]
lemma cartanEilenbergD2_model_naturality (f : X ⟶ Y) :
    cartanEilenbergModelSecondPageMap F G f 0 1 ≫ cartanEilenbergD2 F G Y =
      cartanEilenbergD2 F G X ≫ cartanEilenbergModelSecondPageMap F G f 2 0 := by
  have h := ((cartanEilenbergSpectralSequenceMap F G f).hom 2).comm (0, 1) (2, 0)
  simp only [cartanEilenbergModelSecondPageMap, cartanEilenbergD2,
    Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [Category.assoc] using
    congrArg (fun a => (cartanEilenbergSecondPageIso F G X 0 1).inv ≫ a ≫
      (cartanEilenbergSecondPageIso F G Y 2 0).hom) h

/-- The actual transgression differential preserves ordinary derived coefficient maps. -/
@[reassoc]
lemma cartanEilenbergD2_naturality (f : X ⟶ Y) :
    (G.rightDerived 0).map ((F.rightDerived 1).map f) ≫ cartanEilenbergD2 F G Y =
      cartanEilenbergD2 F G X ≫ (G.rightDerived 2).map ((F.rightDerived 0).map f) := by
  simpa only [cartanEilenbergModelSecondPageMap_eq] using
    cartanEilenbergD2_model_naturality F G f

end CategoryTheory.Grothendieck
