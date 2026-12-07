/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.AugmentedExactComparisonExistence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPrecomposition
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.CommSq

/-!
# Actual derived comparisons for exact precomposition

An exact functor carries an injective resolution to an exact augmented
complex, even when it does not preserve injectives. The existing native
augmented-complex comparison maps this complex into any coaugmented
complex of injective terms. Applying the outer additive functor and
homology gives the derived comparison.

The supplied-resolution homotopy theorem proves independence of the map
and of the source resolution. The result is a morphism; no isomorphism
across a change of coefficient categories is asserted without further
hypotheses. Object and Hom universes of all three categories are retained.
-/

@[expose] public noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (U : C ⥤ D) [U.Additive] [U.PreservesHomology] [U.PreservesMonomorphisms]
  (V : D ⥤ E) [V.Additive]

/-- The actual mapped source complex, without an injectivity assumption on its terms. -/
def exactMappedResolutionComplex {X : C} (I : InjectiveResolution X) : CochainComplex D ℕ :=
  (U.mapHomologicalComplex (.up ℕ)).obj I.cocomplex

/-- The original augmentation is retained by its native degree-zero lift. -/
def exactMappedResolutionCoaugmentation {X : C} (I : InjectiveResolution X) :
    (CochainComplex.single₀ D).obj (U.obj X) ⟶ exactMappedResolutionComplex U I :=
  (CochainComplex.fromSingle₀Equiv (exactMappedResolutionComplex U I) (U.obj X)).symm
    ⟨U.map (I.ι.f 0), by
      change U.map (I.ι.f 0) ≫ U.map (I.cocomplex.d 0 1) = 0
      rw [← U.map_comp, I.ι_f_zero_comp_complex_d, U.map_zero]⟩

@[simp]
lemma exactMappedResolutionCoaugmentation_f_zero {X : C} (I : InjectiveResolution X) :
    (exactMappedResolutionCoaugmentation U I).f 0 = U.map (I.ι.f 0) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

instance exactMappedResolutionCoaugmentation_mono_f_zero {X : C} (I : InjectiveResolution X) :
    Mono ((exactMappedResolutionCoaugmentation U I).f 0) := by
  rw [exactMappedResolutionCoaugmentation_f_zero]
  infer_instance

/-- Exactness of the mapped source includes the original augmentation. -/
lemma exactMappedResolution_exact_zero {X : C} (I : InjectiveResolution X) :
    (ShortComplex.mk (exactMappedResolutionCoaugmentation U I).f 0
      (exactMappedResolutionComplex U I).d 0 1
      (by rw [(exactMappedResolutionCoaugmentation U I).comm 0 1,
        HomologicalComplex.single_obj_d, zero_comp])).Exact := by
  change (ShortComplex.mk (U.map (I.ι.f 0)) (U.map (I.cocomplex.d 0 1)) _).Exact
  exact I.exact₀.map U

/-- Every positive source degree remains exact under the exact input functor. -/
lemma exactMappedResolution_exact_succ {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (ShortComplex.mk (exactMappedResolutionComplex U I).d n (n + 1)
      (exactMappedResolutionComplex U I).d (n + 1) (n + 2)
      ((exactMappedResolutionComplex U I).d_comp_d n (n + 1) (n + 2))).Exact := by
  change (ShortComplex.mk (U.map (I.cocomplex.d n (n + 1)))
    (U.map (I.cocomplex.d (n + 1) (n + 2))) _).Exact
  exact (I.exact_succ n).map U

/-- The actual exact augmented source maps into the supplied injective target over its coefficient map. -/
def exactMappedResolutionToInjectiveTarget {X : C} (I : InjectiveResolution X)
    {Y : D} (K : CochainComplex D ℕ) (κ : (CochainComplex.single₀ D).obj Y ⟶ K)
    (hK : ∀ n : ℕ, Injective (K.X n)) (f : U.obj X ⟶ Y) :
    {a : exactMappedResolutionComplex U I ⟶ K //
      exactMappedResolutionCoaugmentation U I ≫ a = (CochainComplex.single₀ D).map f ≫ κ} :=
  let h := exists_augmentedExactComparison (exactMappedResolutionCoaugmentation U I) κ
    (exactMappedResolution_exact_zero U I) (exactMappedResolution_exact_succ U I) hK f
  ⟨h.choose, h.choose_spec⟩

/-- The derived map into injective terms is computed from that native augmented comparison. -/
def rightDerivedObjToInjectiveTargetWithResolution {X : C} (I : InjectiveResolution X)
    {Y : D} (K : CochainComplex D ℕ) (κ : (CochainComplex.single₀ D).obj Y ⟶ K)
    (hK : ∀ n : ℕ, Injective (K.X n)) (f : U.obj X ⟶ Y) (n : ℕ) :
    ((U ⋙ V).rightDerived n).obj X ⟶ ((V.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (I.isoRightDerivedObj (U ⋙ V) n).hom ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ V)) (.up ℕ)).hom.app I.cocomplex) n ≫
    HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map
      (exactMappedResolutionToInjectiveTarget U I K κ hK f).val) n

/-- Any supplied comparison with the actual augmentation equation computes the same map. -/
lemma rightDerivedObjToInjectiveTargetWithResolution_eq {X : C} (I : InjectiveResolution X)
    {Y : D} (K : CochainComplex D ℕ) (κ : (CochainComplex.single₀ D).obj Y ⟶ K)
    (hK : ∀ n : ℕ, Injective (K.X n)) (f : U.obj X ⟶ Y)
    (a : exactMappedResolutionComplex U I ⟶ K)
    (ha : exactMappedResolutionCoaugmentation U I ≫ a = (CochainComplex.single₀ D).map f ≫ κ)
    (n : ℕ) :
    rightDerivedObjToInjectiveTargetWithResolution U V I K κ hK f n =
      (I.isoRightDerivedObj (U ⋙ V) n).hom ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ V)) (.up ℕ)).hom.app I.cocomplex) n ≫
        HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map a) n := by
  have h := augmentedExactComparison_homologyMap_eq V (exactMappedResolutionCoaugmentation U I)
    (exactMappedResolution_exact_zero U I) (exactMappedResolution_exact_succ U I) hK
    (exactMappedResolutionToInjectiveTarget U I K κ hK f).val a
    ((exactMappedResolutionToInjectiveTarget U I K κ hK f).property.trans ha.symm) n
  simp only [rightDerivedObjToInjectiveTargetWithResolution, h]

/-- Native augmentation comparison and homotopy independence also remove the source-resolution choice. -/
lemma rightDerivedObjToInjectiveTargetWithResolution_independent {X : C}
    (I I' : InjectiveResolution X) {Y : D} (K : CochainComplex D ℕ)
    (κ : (CochainComplex.single₀ D).obj Y ⟶ K) (hK : ∀ n : ℕ, Injective (K.X n))
    (f : U.obj X ⟶ Y) (n : ℕ) :
    rightDerivedObjToInjectiveTargetWithResolution U V I K κ hK f n =
      rightDerivedObjToInjectiveTargetWithResolution U V I' K κ hK f n := by
  let β := InjectiveResolution.desc (𝟙 X) I' I
  let βU := (U.mapHomologicalComplex (.up ℕ)).map β
  let a := (exactMappedResolutionToInjectiveTarget U I' K κ hK f).val
  have hβ : exactMappedResolutionCoaugmentation U I ≫ βU =
      exactMappedResolutionCoaugmentation U I' := by
    ext j
    cases j with
    | zero =>
        simp only [HomologicalComplex.comp_f, exactMappedResolutionCoaugmentation_f_zero,
          Functor.mapHomologicalComplex_map_f]
        rw [← U.map_comp, InjectiveResolution.desc_commutes_zero,
          Category.id_comp]
    | succ j =>
        exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (U.obj X)
          (j + 1) (Nat.succ_ne_zero j)).eq_of_src _ _
  have ha : exactMappedResolutionCoaugmentation U I ≫ (βU ≫ a) =
      (CochainComplex.single₀ D).map f ≫ κ := by
    rw [← Category.assoc, hβ]
    exact (exactMappedResolutionToInjectiveTarget U I' K κ hK f).property
  rw [rightDerivedObjToInjectiveTargetWithResolution_eq U V I K κ hK f (βU ≫ a) ha n]
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ V)) (.up ℕ)
  let m := HomologicalComplex.homologyMap (((U ⋙ V).mapHomologicalComplex (.up ℕ)).map β) n
  let mU := HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map βU) n
  have hI : (I.isoRightDerivedObj (U ⋙ V) n).hom ≫ m =
      (I'.isoRightDerivedObj (U ⋙ V) n).hom := by
    simpa only [Functor.map_id, Category.id_comp] using
      (InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 X) I I' β
        (InjectiveResolution.desc_commutes_zero (𝟙 X) I' I) (U ⋙ V) n).symm
  have he : HomologicalComplex.homologyMap (e.hom.app I.cocomplex) n ≫ mU =
      m ≫ HomologicalComplex.homologyMap (e.hom.app I'.cocomplex) n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      (congrArg (fun t => HomologicalComplex.homologyMap t n) (e.hom.naturality β)).symm
  have sI : CommSq (I.isoRightDerivedObj (U ⋙ V) n).hom (𝟙 _) m
      (I'.isoRightDerivedObj (U ⋙ V) n).hom := ⟨by simpa only [Category.id_comp] using hI⟩
  have se : CommSq (HomologicalComplex.homologyMap (e.hom.app I.cocomplex) n)
      m mU (HomologicalComplex.homologyMap (e.hom.app I'.cocomplex) n) := ⟨he⟩
  simpa only [rightDerivedObjToInjectiveTargetWithResolution,
    HomologicalComplex.homologyMap_comp, Category.assoc, Category.id_comp] using
      congrArg (fun t => t ≫ HomologicalComplex.homologyMap
        ((V.mapHomologicalComplex (.up ℕ)).map a) n) (sI.horiz_comp se).w

/-- In a supplied target resolution, the comparison returns to the ordinary derived object. -/
def rightDerivedCompMapWithResolutions {X : C} (I : InjectiveResolution X)
    {Y : D} (J : InjectiveResolution Y) (f : U.obj X ⟶ Y) (n : ℕ) :
    ((U ⋙ V).rightDerived n).obj X ⟶ (V.rightDerived n).obj Y :=
  rightDerivedObjToInjectiveTargetWithResolution U V I J.cocomplex J.ι J.injective f n ≫
    (J.isoRightDerivedObj V n).inv

/-- The ordinary target-derived map is independent of the supplied target resolution. -/
lemma rightDerivedCompMapWithResolutions_target_independent {X : C} (I : InjectiveResolution X)
    {Y : D} (J J' : InjectiveResolution Y) (f : U.obj X ⟶ Y) (n : ℕ) :
    rightDerivedCompMapWithResolutions U V I J f n =
      rightDerivedCompMapWithResolutions U V I J' f n := by
  let β := InjectiveResolution.desc (𝟙 Y) J' J
  let a := (exactMappedResolutionToInjectiveTarget U I J.cocomplex J.ι J.injective f).val
  have hβ : J.ι ≫ β = J'.ι := by
    simpa only [Functor.map_id, Category.id_comp] using
      InjectiveResolution.desc_commutes (𝟙 Y) J' J
  have ha : exactMappedResolutionCoaugmentation U I ≫ (a ≫ β) =
      (CochainComplex.single₀ D).map f ≫ J'.ι := by
    rw [← Category.assoc,
      (exactMappedResolutionToInjectiveTarget U I J.cocomplex J.ι J.injective f).property,
      Category.assoc, hβ]
  have hJ : HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map β) n ≫
      (J'.isoRightDerivedObj V n).inv = (J.isoRightDerivedObj V n).inv := by
    simpa only [Functor.map_id, Category.comp_id] using
      (InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 Y) J J' β
        (InjectiveResolution.desc_commutes_zero (𝟙 Y) J' J) V n).symm
  simp only [rightDerivedCompMapWithResolutions]
  rw [rightDerivedObjToInjectiveTargetWithResolution_eq U V I J'.cocomplex J'.ι
    J'.injective f (a ≫ β) ha n]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
  rw [hJ]

/-- Source and target comparison choices do not alter the ordinary derived comparison. -/
lemma rightDerivedCompMapWithResolutions_independent {X : C} (I I' : InjectiveResolution X)
    {Y : D} (J J' : InjectiveResolution Y) (f : U.obj X ⟶ Y) (n : ℕ) :
    rightDerivedCompMapWithResolutions U V I J f n =
      rightDerivedCompMapWithResolutions U V I' J' f n := by
  rw [rightDerivedCompMapWithResolutions_target_independent U V I J J' f n]
  simp only [rightDerivedCompMapWithResolutions]
  rw [rightDerivedObjToInjectiveTargetWithResolution_independent U V I I']

/-- Exact precomposition has an actual ordinary derived comparison even when injectives are not preserved. -/
def rightDerivedCompMap (X : C) (n : ℕ) :
    ((U ⋙ V).rightDerived n).obj X ⟶ (V.rightDerived n).obj (U.obj X) :=
  rightDerivedCompMapWithResolutions U V (injectiveResolution X)
    (injectiveResolution (U.obj X)) (𝟙 (U.obj X)) n

/-- Actual coefficient lifts in both categories commute with the supplied augmented comparison. -/
@[reassoc]
lemma rightDerivedCompMapWithResolutions_naturality
    {X X' : C} (I : InjectiveResolution X) (I' : InjectiveResolution X')
    (J : InjectiveResolution (U.obj X)) (J' : InjectiveResolution (U.obj X'))
    {f : X ⟶ X'} (φ : InjectiveResolution.Hom I I' f)
    (ψ : InjectiveResolution.Hom J J' (U.map f)) (n : ℕ) :
    ((U ⋙ V).rightDerived n).map f ≫
        rightDerivedCompMapWithResolutions U V I' J' (𝟙 (U.obj X')) n =
      rightDerivedCompMapWithResolutions U V I J (𝟙 (U.obj X)) n ≫
        (V.rightDerived n).map (U.map f) := by
  let a := (exactMappedResolutionToInjectiveTarget U I J.cocomplex J.ι
    J.injective (𝟙 (U.obj X))).val
  let b := (exactMappedResolutionToInjectiveTarget U I' J'.cocomplex J'.ι
    J'.injective (𝟙 (U.obj X'))).val
  let β := (U.mapHomologicalComplex (.up ℕ)).map φ.hom
  have ha : exactMappedResolutionCoaugmentation U I ≫ a = J.ι := by
    simpa only [Functor.map_id, Category.id_comp] using
      (exactMappedResolutionToInjectiveTarget U I J.cocomplex J.ι
        J.injective (𝟙 (U.obj X))).property
  have hb : exactMappedResolutionCoaugmentation U I' ≫ b = J'.ι := by
    simpa only [Functor.map_id, Category.id_comp] using
      (exactMappedResolutionToInjectiveTarget U I' J'.cocomplex J'.ι
        J'.injective (𝟙 (U.obj X'))).property
  have hβ : exactMappedResolutionCoaugmentation U I ≫ β =
      (CochainComplex.single₀ D).map (U.map f) ≫ exactMappedResolutionCoaugmentation U I' := by
    apply HomologicalComplex.hom_ext
    intro j
    cases j with
    | zero =>
        simp only [HomologicalComplex.comp_f, exactMappedResolutionCoaugmentation_f_zero,
          Functor.mapHomologicalComplex_map_f, CochainComplex.single₀_map_f_zero]
        rw [← U.map_comp, φ.ι_f_zero_comp_hom_f_zero,
          CochainComplex.single₀_map_f_zero, U.map_comp]
    | succ j =>
        exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (U.obj X)
          (j + 1) (Nat.succ_ne_zero j)).eq_of_src _ _
  have hab : exactMappedResolutionCoaugmentation U I ≫ (β ≫ b) =
      exactMappedResolutionCoaugmentation U I ≫ (a ≫ ψ.hom) := by
    rw [← Category.assoc, hβ, Category.assoc, hb, ← Category.assoc, ha]
    exact ψ.ι_comp_hom.symm
  have hcompare :
      HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map β) n ≫
          HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map b) n =
        HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map a) n ≫
          HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map ψ.hom) n := by
    simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using
      augmentedExactComparison_homologyMap_eq V (exactMappedResolutionCoaugmentation U I)
        (exactMappedResolution_exact_zero U I) (exactMappedResolution_exact_succ U I)
        J'.injective (β ≫ b) (a ≫ ψ.hom) hab n
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ V)) (.up ℕ)
  let eI := (I.isoRightDerivedObj (U ⋙ V) n).hom ≫
    HomologicalComplex.homologyMap (e.hom.app I.cocomplex) n
  let eI' := (I'.isoRightDerivedObj (U ⋙ V) n).hom ≫
    HomologicalComplex.homologyMap (e.hom.app I'.cocomplex) n
  have hI : ((U ⋙ V).rightDerived n).map f ≫ (I'.isoRightDerivedObj (U ⋙ V) n).hom =
      (I.isoRightDerivedObj (U ⋙ V) n).hom ≫
        HomologicalComplex.homologyMap (((U ⋙ V).mapHomologicalComplex (.up ℕ)).map φ.hom) n :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f I I' φ.hom
      (by simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero)
      (U ⋙ V) n
  have hC :
      HomologicalComplex.homologyMap (((U ⋙ V).mapHomologicalComplex (.up ℕ)).map φ.hom) n ≫
          HomologicalComplex.homologyMap (e.hom.app I'.cocomplex) n =
        HomologicalComplex.homologyMap (e.hom.app I.cocomplex) n ≫
          HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map β) n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun t => HomologicalComplex.homologyMap t n) (e.hom.naturality φ.hom)
  have he : ((U ⋙ V).rightDerived n).map f ≫ eI' = eI ≫
      HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map β) n := by
    dsimp only [eI, eI']
    rw [← Category.assoc, hI, Category.assoc, hC]
    simp only [Category.assoc]
  have hJ : HomologicalComplex.homologyMap
      ((V.mapHomologicalComplex (.up ℕ)).map ψ.hom) n ≫ (J'.isoRightDerivedObj V n).inv =
    (J.isoRightDerivedObj V n).inv ≫ (V.rightDerived n).map (U.map f) :=
    (InjectiveResolution.isoRightDerivedObj_inv_naturality (U.map f) J J' ψ.hom
      (by simpa only [CochainComplex.single₀_map_f_zero] using ψ.ι_f_zero_comp_hom_f_zero) V n).symm
  change ((U ⋙ V).rightDerived n).map f ≫
      (eI' ≫ HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map b) n ≫
        (J'.isoRightDerivedObj V n).inv) =
    (eI ≫ HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map a) n ≫
      (J.isoRightDerivedObj V n).inv) ≫ (V.rightDerived n).map (U.map f)
  calc
    _ = (((U ⋙ V).rightDerived n).map f ≫ eI') ≫
        HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map b) n ≫
          (J'.isoRightDerivedObj V n).inv := by simp only [Category.assoc]
    _ = eI ≫ (HomologicalComplex.homologyMap
        ((V.mapHomologicalComplex (.up ℕ)).map β) n ≫
          HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map b) n) ≫
            (J'.isoRightDerivedObj V n).inv := by rw [he]; simp only [Category.assoc]
    _ = eI ≫ (HomologicalComplex.homologyMap
        ((V.mapHomologicalComplex (.up ℕ)).map a) n ≫
          HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map ψ.hom) n) ≫
            (J'.isoRightDerivedObj V n).inv := by rw [hcompare]
    _ = _ := by simp only [Category.assoc]; rw [hJ]; simp only [Category.assoc]

/-- The canonical exact-precomposition map preserves every original coefficient morphism. -/
@[reassoc]
lemma rightDerivedCompMap_naturality {X X' : C} (f : X ⟶ X') (n : ℕ) :
    ((U ⋙ V).rightDerived n).map f ≫ rightDerivedCompMap U V X' n =
      rightDerivedCompMap U V X n ≫ (V.rightDerived n).map (U.map f) := by
  let I := injectiveResolution X
  let I' := injectiveResolution X'
  let J := injectiveResolution (U.obj X)
  let J' := injectiveResolution (U.obj X')
  let φ : InjectiveResolution.Hom I I' f := {
    hom := InjectiveResolution.desc f I' I
    ι_f_zero_comp_hom_f_zero := by
      simpa only [CochainComplex.single₀_map_f_zero] using
        InjectiveResolution.desc_commutes_zero f I' I }
  let ψ : InjectiveResolution.Hom J J' (U.map f) := {
    hom := InjectiveResolution.desc (U.map f) J' J
    ι_f_zero_comp_hom_f_zero := by
      simpa only [CochainComplex.single₀_map_f_zero] using
        InjectiveResolution.desc_commutes_zero (U.map f) J' J }
  exact rightDerivedCompMapWithResolutions_naturality U V I I' J J' φ ψ n

/-- Exact precomposition has a natural derived comparison, built from the actual augmented models. -/
def exactPrecompositionRightDerivedNatTrans (n : ℕ) :
    (U ⋙ V).rightDerived n ⟶ U ⋙ V.rightDerived n where
  app X := rightDerivedCompMap U V X n
  naturality f := rightDerivedCompMap_naturality U V f n

section PreservesInjectives

variable [U.PreservesInjectiveObjects]

private lemma mappedResolution_coaugmentation_eq {X : C} (I : InjectiveResolution X) :
    exactMappedResolutionCoaugmentation U I = (mapInjectiveResolution U I).ι := by
  ext j
  cases j with
  | zero =>
      simp only [exactMappedResolutionCoaugmentation_f_zero, mapInjectiveResolution,
        HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Functor.map_id,
        Category.id_comp, Category.comp_id]
  | succ j =>
      exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (U.obj X)
        (j + 1) (Nat.succ_ne_zero j)).eq_of_src _ _

/-- When injectives are preserved, the actual comparison map is the already constructed native-resolution
isomorphism. -/
lemma rightDerivedCompMap_eq_iso (X : C) (n : ℕ) :
    rightDerivedCompMap U V X n = (rightDerivedCompIsoOfPreservesInjectiveObjects U V X n).hom := by
  let I := injectiveResolution X
  let J := mapInjectiveResolution U I
  rw [rightDerivedCompMap,
    rightDerivedCompMapWithResolutions_target_independent U V I
      (injectiveResolution (U.obj X)) J (𝟙 (U.obj X)) n]
  have ha : exactMappedResolutionCoaugmentation U I ≫ 𝟙 J.cocomplex =
      (CochainComplex.single₀ D).map (𝟙 (U.obj X)) ≫ J.ι := by
    rw [mappedResolution_coaugmentation_eq, Functor.map_id, Category.id_comp, Category.comp_id]
  simp only [rightDerivedCompMapWithResolutions]
  rw [rightDerivedObjToInjectiveTargetWithResolution_eq U V I J.cocomplex J.ι
    J.injective (𝟙 (U.obj X)) (𝟙 J.cocomplex) ha n]
  simp only [rightDerivedCompIsoOfPreservesInjectiveObjects, Functor.map_id,
    HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp,
    Iso.trans_hom, Category.assoc]

end PreservesInjectives

end CategoryTheory.Functor
