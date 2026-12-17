/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# The native cocycle sign of a projective presentation

The existing two-term projective presentation is compared directly with
the native cone of its first arrow. Its degree-one projection is the
original single cocycle. The native standard cone triangle uses the
negative first projection, so `extMk k` is the negative of the positive
Yoneda class `extClass.comp (mk₀ k)`.

The comparison is an actual cone lift. Its augmentation equation and
projection equation are proved from the native single-cochain differential
and cone formulas. No prescribed extension class or comparison Iso is an
input. The category, Ext and derived-category universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C]

section Augmentation

variable [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {X Y : C} (P : ProjectiveResolution X)

/-- The native Ext cocycle, read after the actual projective augmentation. -/
theorem extMk_hom_after_augmentation {n : ℕ} (f : P.complex.X n ⟶ Y)
    (m : ℕ) (hm : n + 1 = m) (hf : P.complex.d m n ≫ f = 0) :
    DerivedCategory.Q.map P.π' ≫ (P.extMk f m hm hf).hom =
      ShiftedHom.map (Cocycle.equivHomShift.symm
        (Cocycle.toSingleMk ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f) (by simp)
          (-(m : ℤ)) (by lia)
          (by simpa [P.cochainComplex_d _ _ m n rfl rfl]))) DerivedCategory.Q := by
  rw [P.extMk_hom f m hm hf]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp]
  rw [ShiftedHom.mk₀_comp]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  exact ShiftedHom.comp_mk₀_id _ (0 : ℤ) rfl

end Augmentation

section Presentation

variable (S : ShortComplex C) (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]

local notation "P" => ofPresentation S hS
local notation "single" => CochainComplex.singleFunctor C (0 : ℤ)
local notation "cone" =>
  CochainComplex.mappingCone (Functor.map (CochainComplex.singleFunctor C (0 : ℤ)) S.f)

/-- An original degree-one coefficient gives a native single cocycle in the existing model. -/
def presentationCoefficientCocycle {Y : C} (k : S.X₁ ⟶ Y) :
    Cocycle (P).cochainComplex ((single).obj Y) 1 :=
  let k' : (P).complex.X 1 ⟶ Y := k
  Cocycle.toSingleMk (X := Y) (((P).cochainComplexXIso (-1) 1 rfl).hom ≫ k') (by decide)
    (-2) (by decide) (by
      rw [(P).cochainComplex_d (-2) (-1) 2 1 rfl rfl]
      have hd : (P).complex.d 2 1 = 0 := presentationComplex_d_succ S 0
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hd,
        CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp])

/-- An actual compatible lift into the presentation makes every degree-one coefficient closed. -/
theorem presentationLift_coefficient_closed {Y : C} (Q : ProjectiveResolution S.X₃)
    (φ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    Q.complex.d 2 1 ≫ (φ.hom.f 1 ≫ k) = 0 := by
  let k' : (P).complex.X 1 ⟶ Y := k
  have hd : (P).complex.d 2 1 = 0 := presentationComplex_d_succ S 0
  change Q.complex.d 2 1 ≫ (φ.hom.f 1 ≫ k') = 0
  calc
    _ = (φ.hom.f 2 ≫ (P).complex.d 2 1) ≫ k' := by
      simpa only [Category.assoc] using
        congrArg (fun f : Q.complex.X 2 ⟶ (P).complex.X 1 => f ≫ k')
          (φ.hom.comm 2 1).symm
    _ = 0 := by simp only [hd, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- The actual lifted coefficient is a native single cocycle in every supplied resolution. -/
def resolutionPresentationCoefficientCocycle {Y : C} (Q : ProjectiveResolution S.X₃)
    (φ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    Cocycle Q.cochainComplex ((single).obj Y) 1 :=
  let k' : (P).complex.X 1 ⟶ Y := k
  Cocycle.toSingleMk (X := Y)
    ((Q.cochainComplexXIso (-1) 1 rfl).hom ≫ φ.hom.f 1 ≫ k') (by decide)
    (-2) (by decide) (by
      rw [Q.cochainComplex_d (-2) (-1) 2 1 rfl rfl]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, CategoryTheory.Limits.comp_zero] using
        congrArg (fun f : Q.complex.X 2 ⟶ Y =>
          (Q.cochainComplexXIso (-2) 2 rfl).hom ≫ f)
          (presentationLift_coefficient_closed S hS Q φ k'))

/-- The lifted native cocycle has its explicit original degree-one component. -/
theorem resolutionPresentationCoefficientCocycle_v {Y : C} (Q : ProjectiveResolution S.X₃)
    (φ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    (resolutionPresentationCoefficientCocycle S hS Q φ k).1.v (-1) 0 (by decide) =
      ((Q.cochainComplexXIso (-1) 1 rfl).hom ≫ φ.hom.f 1 ≫ k) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv := by
  change (Cochain.toSingleMk (p := -1) (q := 0) (n := 1)
    ((Q.cochainComplexXIso (-1) 1 rfl).hom ≫ φ.hom.f 1 ≫ k) (by decide)).v
      (-1) 0 (by decide) = _
  exact Cochain.toSingleMk_v _ _

/-- The original degree-zero identity is a single cochain of the presentation model. -/
def presentationDegreeZeroCochain : Cochain (P).cochainComplex ((single).obj S.X₂) 0 :=
  let f₀ : (P).cochainComplex.X 0 ⟶ S.X₂ := ((P).cochainComplexXIso 0 0 rfl).hom
  Cochain.toSingleMk (X := S.X₂) f₀ rfl

/-- The native single-cochain differential is negative, cancelling the first presentation arrow. -/
theorem presentationConeLift_relation :
    δ 0 1 (presentationDegreeZeroCochain S hS) +
        (presentationCoefficientCocycle S hS (𝟙 S.X₁)).1.comp
          (Cochain.ofHom ((single).map S.f)) (add_zero 1) = 0 := by
  let f₀ : (P).cochainComplex.X 0 ⟶ S.X₂ := ((P).cochainComplexXIso 0 0 rfl).hom
  let f₁ : (P).cochainComplex.X (-1) ⟶ S.X₁ := ((P).cochainComplexXIso (-1) 1 rfl).hom
  have hd : (P).cochainComplex.d (-1) 0 ≫ f₀ = f₁ ≫ S.f := by
    change (P).cochainComplex.d (-1) 0 ≫ ((P).cochainComplexXIso 0 0 rfl).hom =
      ((P).cochainComplexXIso (-1) 1 rfl).hom ≫ S.f
    erw [(P).cochainComplex_d (-1) 0 1 0 rfl rfl, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, presentationComplex_d_zero]
    rfl
  have hf₁ : ((P).cochainComplexXIso (-1) 1 rfl).hom ≫ (𝟙 S.X₁) = f₁ :=
    Category.comp_id ((P).cochainComplexXIso (-1) 1 rfl).hom
  have hc : (presentationCoefficientCocycle S hS (𝟙 S.X₁)).1 =
      Cochain.toSingleMk (X := S.X₁) f₁ (by decide) := by
    change Cochain.toSingleMk (X := S.X₁)
      (((P).cochainComplexXIso (-1) 1 rfl).hom ≫ (𝟙 S.X₁)) (by decide) = _
    exact congrArg (fun f : (P).cochainComplex.X (-1) ⟶ S.X₁ =>
      Cochain.toSingleMk (X := S.X₁) f (show (-1 : ℤ) + 1 = 0 by decide)) hf₁
  rw [hc]
  change δ 0 1 (Cochain.toSingleMk (X := S.X₂) (p := 0) (q := 0) (n := 0) f₀ rfl) +
      (Cochain.toSingleMk (X := S.X₁) f₁ (by decide)).comp
        (Cochain.ofHom ((single).map S.f)) (add_zero 1) = 0
  rw [← Cochain.toSingleMk_postcomp, Cochain.δ_toSingleMk _ _ 1 (-1) (by decide), hd]
  simp only [Int.negOnePow_one, Units.neg_smul, one_smul, neg_add_cancel]

/-- The actual native cone lift of the original two-term projective presentation. -/
def presentationConeComparison : (P).cochainComplex ⟶ cone :=
  CochainComplex.mappingCone.lift ((single).map S.f)
    (presentationCoefficientCocycle S hS (𝟙 S.X₁)) (presentationDegreeZeroCochain S hS)
    (presentationConeLift_relation S hS)

/-- The actual cone comparison preserves the original augmentation. -/
@[reassoc]
theorem presentationConeComparison_augmentation :
    presentationConeComparison S hS ≫
        CochainComplex.mappingCone.descShortComplex (S.map single) = (P).π' := by
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f]
  change (CochainComplex.mappingCone.lift ((single).map S.f)
      (presentationCoefficientCocycle S hS (𝟙 S.X₁)) (presentationDegreeZeroCochain S hS)
      (presentationConeLift_relation S hS)).f 0 ≫
        (CochainComplex.mappingCone.descShortComplex (S.map single)).f 0 = (P).π'.f 0
  rw [CochainComplex.mappingCone.lift_f _ _ _ _ 0 1 rfl]
  have hInl : (CochainComplex.mappingCone.inl ((single).map S.f)).v 1 0 (by decide) ≫
      (CochainComplex.mappingCone.descShortComplex (S.map single)).f 0 = 0 :=
    CochainComplex.mappingCone.inl_v_descShortComplex_f (S.map single) 1 0 (by decide)
  have hInr : (CochainComplex.mappingCone.inr ((single).map S.f)).f 0 ≫
      (CochainComplex.mappingCone.descShortComplex (S.map single)).f 0 =
        ((single).map S.g).f 0 :=
    CochainComplex.mappingCone.inr_f_descShortComplex_f (S.map single) 0
  simp only [Preadditive.add_comp, Category.assoc, hInl, hInr,
    CategoryTheory.Limits.comp_zero, zero_add]
  rw [(P).π'_f_zero]
  let f₀ : (P).cochainComplex.X 0 ⟶ S.X₂ := ((P).cochainComplexXIso 0 0 rfl).hom
  change (Cochain.toSingleMk (X := S.X₂) (p := 0) (q := 0) (n := 0) f₀ rfl).v 0 0 rfl ≫
      ((single).map S.g).f 0 =
    ((P).cochainComplexXIso 0 0 rfl).hom ≫ (presentationAugmentation S).f 0 ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv
  have hSingle := HomologicalComplex.single_map_f_self (V := C) (.up ℤ) (0 : ℤ) S.g
  calc
    (Cochain.toSingleMk (X := S.X₂) (p := 0) (q := 0) (n := 0) f₀ rfl).v 0 0 rfl ≫
        ((single).map S.g).f 0 =
        (f₀ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).inv) ≫
          ((single).map S.g).f 0 :=
      congrArg (fun f => f ≫ ((single).map S.g).f 0)
        (Cochain.toSingleMk_v (K := (P).cochainComplex) (p := 0) (q := 0) (n := 0) f₀ rfl)
    _ = (f₀ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).inv) ≫
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).hom ≫ S.g ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv) :=
      congrArg (fun f => (f₀ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).inv) ≫ f)
        hSingle
    _ = f₀ ≫ S.g ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = ((P).cochainComplexXIso 0 0 rfl).hom ≫ (presentationAugmentation S).f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv :=
      congrArg (fun f => f₀ ≫ f ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv)
        (presentationAugmentation_f_zero S).symm

/-- The actual cone comparison reads its first projection as the original degree-one cocycle. -/
theorem presentationConeComparison_fst :
    (CochainComplex.mappingCone.fst ((single).map S.f)).precomp
        (presentationConeComparison S hS) =
      presentationCoefficientCocycle S hS (𝟙 S.X₁) := by
  ext : 1
  exact CochainComplex.mappingCone.lift_fst ((single).map S.f)
    (presentationCoefficientCocycle S hS (𝟙 S.X₁)) (presentationDegreeZeroCochain S hS)
    (presentationConeLift_relation S hS)

/-- The native cone triangle uses the negative of the original degree-one cocycle. -/
theorem presentationConeComparison_triangle :
    presentationConeComparison S hS ≫ (CochainComplex.mappingCone.triangle ((single).map S.f)).mor₃ =
      Cocycle.equivHomShift.symm (-presentationCoefficientCocycle S hS (𝟙 S.X₁)) := by
  have ht : (CochainComplex.mappingCone.triangle ((single).map S.f)).mor₃ =
      Cocycle.equivHomShift.symm (-CochainComplex.mappingCone.fst ((single).map S.f)) := rfl
  rw [ht, ← Cocycle.equivHomShift_symm_precomp]
  congr 1
  ext : 1
  change (Cochain.ofHom (presentationConeComparison S hS)).comp
      (-(CochainComplex.mappingCone.fst ((single).map S.f)).1) (zero_add 1) = _
  rw [Cochain.comp_neg]
  exact congrArg Neg.neg (congrArg Subtype.val (presentationConeComparison_fst S hS))

section Ext

variable [HasExt.{w} C]

/-- The native canonical identity cocycle represents the negative positive-Yoneda extension. -/
theorem ofPresentation_extMk_id_eq_neg_extClass :
    (P).extMk (𝟙 S.X₁) 2 rfl
        (by change (presentationComplex S).d 2 1 ≫ 𝟙 S.X₁ = 0
            erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]) = -hS.extClass := by
  letI := HasDerivedCategory.standard C
  have hYon : DerivedCategory.Q.map (P).π' ≫ hS.singleδ =
      ShiftedHom.map
        (Cocycle.equivHomShift.symm (-presentationCoefficientCocycle S hS (𝟙 S.X₁)))
        DerivedCategory.Q := by
    rw [← presentationConeComparison_augmentation S hS, Functor.map_comp, Category.assoc,
      hS.descShortComplex_singleδ, ← Functor.map_comp_assoc,
      presentationConeComparison_triangle]
    rfl
  have hk : (P).complex.d 2 1 ≫ (𝟙 S.X₁) = 0 := by
    change (presentationComplex S).d 2 1 ≫ 𝟙 S.X₁ = 0
    erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]
  apply Ext.homEquiv.injective
  apply (cancel_epi (DerivedCategory.Q.map (P).π')).1
  change DerivedCategory.Q.map (P).π' ≫ ((P).extMk (n := 1) (𝟙 S.X₁) 2 rfl hk).hom =
    DerivedCategory.Q.map (P).π' ≫ (-hS.extClass).hom
  calc
    _ = ShiftedHom.map
        (Cocycle.equivHomShift.symm (presentationCoefficientCocycle S hS (𝟙 S.X₁)))
        DerivedCategory.Q :=
      extMk_hom_after_augmentation P (n := 1)
        (show (P).complex.X 1 ⟶ S.X₁ from 𝟙 S.X₁) 2 rfl hk
    _ = -ShiftedHom.map
        (Cocycle.equivHomShift.symm (-presentationCoefficientCocycle S hS (𝟙 S.X₁)))
        DerivedCategory.Q := by
      simp only [map_neg, ShiftedHom.map, Functor.map_neg, Preadditive.neg_comp, neg_neg]
    _ = -(DerivedCategory.Q.map (P).π' ≫ hS.singleδ) := congrArg Neg.neg hYon.symm
    _ = _ := by
      rw [Ext.neg_hom, ShortComplex.ShortExact.extClass_hom, Preadditive.comp_neg]

/-- Every native canonical coefficient cocycle has the same earned negative Yoneda sign. -/
theorem ofPresentation_extMk_eq_neg_extClass_comp {Y : C} (k : S.X₁ ⟶ Y) :
    (P).extMk k 2 rfl
        (by change (presentationComplex S).d 2 1 ≫ k = 0
            erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]) =
      -(hS.extClass.comp (Ext.mk₀ k) (add_zero 1)) := by
  have h := congrArg (fun x : Ext S.X₃ S.X₁ 1 => x.comp (Ext.mk₀ k) (add_zero 1))
    (ofPresentation_extMk_id_eq_neg_extClass S hS)
  have hc := extMk_comp_mk₀ P (n := 1)
    (show (P).complex.X 1 ⟶ S.X₁ from 𝟙 S.X₁) 2 rfl
    (by change (presentationComplex S).d 2 1 ≫ 𝟙 S.X₁ = 0
        erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]) k
  have hid : (show (P).complex.X 1 ⟶ S.X₁ from 𝟙 S.X₁) ≫ k =
      (show (P).complex.X 1 ⟶ Y from k) := Category.id_comp k
  have hm := congrArg
    (fun f : (P).complex.X 1 ⟶ Y => (P).extMk (n := 1) f 2 rfl
      (by change (presentationComplex S).d 2 1 ≫ f = 0
          erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp])) hid
  simpa only [Ext.neg_comp] using hm.symm.trans (hc.symm.trans h)

/-- Negating the original coefficient cocycle gives exactly the positive native Yoneda class. -/
theorem ofPresentation_extMk_neg_eq_extClass_comp {Y : C} (k : S.X₁ ⟶ Y) :
    (P).extMk (-k) 2 rfl
        (by change (presentationComplex S).d 2 1 ≫ (-k) = 0
            erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]) =
      hS.extClass.comp (Ext.mk₀ k) (add_zero 1) := by
  have hk : (P).complex.d 2 1 ≫ k = 0 := by
    change (presentationComplex S).d 2 1 ≫ k = 0
    erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]
  calc
    _ = -((P).extMk k 2 rfl hk) := (neg_extMk P (n := 1) k 2 rfl hk).symm
    _ = _ := by rw [ofPresentation_extMk_eq_neg_extClass_comp, neg_neg]

/-- The positive native Yoneda class has an explicit negative single-cocycle representative. -/
theorem ofPresentation_extEquiv_extClass_comp {Y : C} (k : S.X₁ ⟶ Y) :
    (P).extEquivCohomologyClass (hS.extClass.comp (Ext.mk₀ k) (add_zero 1)) =
      CohomologyClass.mk (presentationCoefficientCocycle S hS (-k)) := by
  erw [← ofPresentation_extMk_neg_eq_extClass_comp S hS k]
  exact extEquivCohomologyClass_extMk P (n := 1) (-k) 2 rfl
    (by change (presentationComplex S).d 2 1 ≫ (-k) = 0
        erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp])

/-- The actual lifted native Ext constructor retains the same negative original Yoneda sign. -/
theorem resolutionPresentation_extMk_eq_neg_extClass_comp {Y : C}
    (Q : ProjectiveResolution S.X₃) (φ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    Q.extMk (φ.hom.f 1 ≫ k) 2 rfl (presentationLift_coefficient_closed S hS Q φ k) =
      -(hS.extClass.comp (Ext.mk₀ k) (add_zero 1)) := by
  have h := mk₀_comp_extMk (R := P) k 2 rfl
    (by change (presentationComplex S).d 2 1 ≫ k = 0
        erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]) φ
  simpa only [Ext.mk₀_id_comp, ofPresentation_extMk_eq_neg_extClass_comp] using h.symm

/-- The actual lift of the negative coefficient gives the positive original Yoneda class. -/
theorem resolutionPresentation_extMk_neg_eq_extClass_comp {Y : C}
    (Q : ProjectiveResolution S.X₃) (φ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    Q.extMk (φ.hom.f 1 ≫ (-k)) 2 rfl
        (presentationLift_coefficient_closed S hS Q φ (-k)) =
      hS.extClass.comp (Ext.mk₀ k) (add_zero 1) := by
  have h := mk₀_comp_extMk (R := P) (-k) 2 rfl
    (by change (presentationComplex S).d 2 1 ≫ (-k) = 0
        erw [presentationComplex_d_succ, CategoryTheory.Limits.zero_comp]) φ
  simpa only [Ext.mk₀_id_comp, ofPresentation_extMk_neg_eq_extClass_comp] using h.symm

/-- The positive original Yoneda class has an explicit lifted negative-cocycle representative. -/
theorem resolutionPresentationPositiveCocycle_mk {Y : C}
    (Q : ProjectiveResolution S.X₃) (φ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    CohomologyClass.mk (resolutionPresentationCoefficientCocycle S hS Q φ (-k)) =
      Q.extEquivCohomologyClass (hS.extClass.comp (Ext.mk₀ k) (add_zero 1)) := by
  erw [← resolutionPresentation_extMk_neg_eq_extClass_comp S hS Q φ k]
  exact (extEquivCohomologyClass_extMk Q (φ.hom.f 1 ≫ (-k)) 2 rfl
    (presentationLift_coefficient_closed S hS Q φ (-k))).symm

/-- Different actual identity lifts give the same explicit positive cocycle class. -/
theorem resolutionPresentationPositiveCocycle_mk_eq {Y : C}
    (Q : ProjectiveResolution S.X₃) (φ ψ : Hom Q P (𝟙 S.X₃)) (k : S.X₁ ⟶ Y) :
    CohomologyClass.mk (resolutionPresentationCoefficientCocycle S hS Q φ (-k)) =
      CohomologyClass.mk (resolutionPresentationCoefficientCocycle S hS Q ψ (-k)) := by
  rw [resolutionPresentationPositiveCocycle_mk, resolutionPresentationPositiveCocycle_mk]

end Ext
end Presentation

end CategoryTheory.ProjectiveResolution
