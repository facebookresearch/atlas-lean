/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua; private regression reusing the published primitive and product models.
module

import MathlibExt.Algebra.Homology.TwistingMaurerCartanReduced
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.NormNum

/-!
# A nonzero reduced Maurer–Cartan twist with two distinct augmentations

The primitive coalgebra is I ⊕ ℤ[-1], with Δ(u)=1⊗u+u⊗1. The native product of two
unit monoids gives the degree-zero coefficient algebra ℤ×ℤ. The degree-one twist sends
u to (0,1), so it is reduced for the first projection. Its Maurer–Cartan equation follows
from the actual degree support. The algebra swap sends its value to (1,0); the second
projection then gives zero, whereas the first gives one. These are independent probes
of the original primitive input, and the positive transport uses IsReducedMaurerCartan.map.

The original 669-line client and all production modules remain unchanged. Their primitive
and product helpers are private, so this separate test reconstructs the same native maps.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex

namespace MathlibExtTest.ReducedMaurerCartanTwoAugmentations

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H
private abbrev Z : M := ModuleCat.of ℤ ℤ

local instance gradedTensor : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance tensorLeftEmpty : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance tensorRightEmpty : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance tensor12 : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance tensor23 : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance tensor4 : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private lemma tensor_add_left_canonical {K L P Q : H}
    (f g : K ⟶ L) (h : P ⟶ Q) :
    tensorHom (f + g) h = tensorHom f h + tensorHom g h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_left (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)
private lemma tensor_add_right_canonical {K L P Q : H}
    (f : K ⟶ L) (g h : P ⟶ Q) :
    tensorHom f (g + h) = tensorHom f g + tensorHom f h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_right (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)

local instance cochainMonoidalPreadditive : MonoidalPreadditive H where
  whiskerLeft_zero := by
    intro X Y Z
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerLeft_eq_mapBifunctorMap] using
        HomologicalComplex.tensorHom_zero (𝟙 X : X ⟶ X)
  zero_whiskerRight := by
    intro X Y Z
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap] using
        HomologicalComplex.zero_tensorHom (𝟙 X : X ⟶ X)
  whiskerLeft_add := by
    intro X Y Z f g
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerLeft_eq_mapBifunctorMap] using
        tensor_add_right_canonical (𝟙 X) f g
  add_whiskerRight := by
    intro X Y Z f g
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap] using
        tensor_add_left_canonical f g (𝟙 X)


private abbrev U : H := (HomologicalComplex.single M (ComplexShape.up ℤ) (-1)).obj Z
private abbrev C : H := I ⊞ U
private def counit : C ⟶ I := biprod.desc (𝟙 I) 0
private def comul : C ⟶ C ⊗ C :=
  biprod.desc
    ((λ_ I).inv ≫ ((biprod.inl : I ⟶ C) ⊗ₘ (biprod.inl : I ⟶ C)))
    ((λ_ U).inv ≫ ((biprod.inl : I ⟶ C) ⊗ₘ (biprod.inr : U ⟶ C)) +
      (ρ_ U).inv ≫ ((biprod.inr : U ⟶ C) ⊗ₘ (biprod.inl : I ⟶ C)))

local instance primitiveComonoid : ComonObj C where
  counit := counit
  comul := comul
  counit_comul := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, counit, biprod.inl_desc,
        MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, counit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.id_tensorHom]
      monoidal
  comul_counit := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, counit, biprod.inl_desc,
        MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, counit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_zero,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.tensorHom_id]
      monoidal
  comul_assoc := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, biprod.inl_desc]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_add,
        MonoidalPreadditive.add_tensor, add_assoc]
      congr 1
      · monoidal
      · congr 1 <;> monoidal

private def unitProduct (D : Type*) [Category D] [MonoidalCategory D]
    [HasBinaryProduct (𝟙_ D) (𝟙_ D)] :
    LimitCone (pair (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D))) :=
  let F := pair (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D))
  let c₀ : BinaryFan (𝟙_ D) (𝟙_ D) :=
    BinaryFan.mk (prod.fst : (𝟙_ D) ⨯ (𝟙_ D) ⟶ 𝟙_ D) prod.snd
  let e := pairComp (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D)) (Mon.forget D)
  let c : Cone (F ⋙ Mon.forget D) := (Cone.postcompose e.inv).obj c₀
  let hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv e c₀).symm (prodIsProd (𝟙_ D) (𝟙_ D))
  ⟨Mon.limitCone F c hc, Mon.limitConeIsLimit F c hc⟩

private abbrev algebra : Mon H := (unitProduct H).cone.pt
private abbrev A : H := algebra.X
local instance coefficientMonoid : MonObj A := algebra.mon
private abbrev p₀Mon : algebra ⟶ Mon.mk I :=
  (unitProduct H).cone.π.app ⟨WalkingPair.left⟩
private abbrev p₁Mon : algebra ⟶ Mon.mk I :=
  (unitProduct H).cone.π.app ⟨WalkingPair.right⟩
private abbrev p₀ : A ⟶ I := p₀Mon.hom
private abbrev p₁ : A ⟶ I := p₁Mon.hom
local instance firstAugmentationMonoid : IsMonHom p₀ := p₀Mon.isMonHom_hom
local instance secondAugmentationMonoid : IsMonHom p₁ := p₁Mon.isMonHom_hom

private lemma p₀_eq_fst : p₀ = (prod.fst : A ⟶ I) := by
  simp [p₀, p₀Mon, unitProduct, Mon.limitCone, Cone.postcompose,
    pairComp, diagramIsoPair, mapPairIso]

private lemma p₁_eq_snd : p₁ = (prod.snd : A ⟶ I) := by
  simp [p₁, p₁Mon, unitProduct, Mon.limitCone, Cone.postcompose,
    pairComp, diagramIsoPair, mapPairIso]

private def second : I ⟶ A := prod.lift 0 (𝟙 I)
private lemma second_first : second ≫ p₀ = 0 := by
  rw [p₀_eq_fst]
  exact prod.lift_fst _ _
private lemma second_second : second ≫ p₁ = 𝟙 I := by
  rw [p₁_eq_snd]
  exact prod.lift_snd _ _

private def swapMon : algebra ⟶ algebra :=
  (unitProduct H).isLimit.lift (BinaryFan.mk p₁Mon p₀Mon)
private abbrev swap : A ⟶ A := swapMon.hom
local instance swapMonoid : IsMonHom swap := swapMon.isMonHom_hom
private lemma swap_first : swap ≫ p₀ = p₁ := by
  have h : swapMon ≫ p₀Mon = p₁Mon :=
    (unitProduct H).isLimit.fac (BinaryFan.mk p₁Mon p₀Mon) ⟨WalkingPair.left⟩
  exact congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) h
private lemma swap_second : swap ≫ p₁ = p₀ := by
  have h : swapMon ≫ p₁Mon = p₀Mon :=
    (unitProduct H).isLimit.fac (BinaryFan.mk p₁Mon p₀Mon) ⟨WalkingPair.right⟩
  exact congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) h

private abbrev η : I ⟶ C := biprod.inl
private abbrev unitCoordinate : I.X 0 ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) 0 Z
private abbrev primitiveCoordinate : U.X (-1) ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) (-1) Z
private abbrev unitTau : HomComplex.Cochain C I 1 :=
  HomComplex.Cochain.single (p := -1) (q := 0)
    ((biprod.snd : C ⟶ U).f (-1) ≫ primitiveCoordinate.hom ≫ unitCoordinate.inv) 1
private abbrev τ : HomComplex.Cochain C A 1 :=
  unitTau.comp (HomComplex.Cochain.ofHom second) (add_zero 1)

private lemma coefficient_isZero (q : ℤ) (hq : q ≠ 0) : IsZero (A.X q) := by
  have hI : IsZero (I.X q) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) q hq
  have hprod : IsZero (I.X q ⨯ I.X q) := by
    rw [IsZero.iff_id_eq_zero]
    apply prod.hom_ext <;> exact hI.eq_of_tgt _ _
  exact hprod.of_iso (PreservesLimitPair.iso (eval M (ComplexShape.up ℤ) q) I I)

private lemma degreeTwo_zero (f : HomComplex.Cochain C A 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hq : q = 0
  · rcases hq with rfl
    have hp0 : p ≠ 0 := by intro h; subst p; norm_num at hpq
    have hpm : p ≠ -1 := by intro h; subst p; norm_num at hpq
    have hI : IsZero (I.X p) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) p hp0
    have hU : IsZero (U.X p) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) Z p hpm
    have hC : IsZero (C.X p) := by
      rw [IsZero.iff_id_eq_zero]
      have htotal : 𝟙 (C.X p) =
          (biprod.fst : C ⟶ I).f p ≫ (biprod.inl : I ⟶ C).f p +
            (biprod.snd : C ⟶ U).f p ≫ (biprod.inr : U ⟶ C).f p := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
          HomologicalComplex.id_f] using HomologicalComplex.congr_hom
            (biprod.total : (biprod.fst : C ⟶ I) ≫ (biprod.inl : I ⟶ C) +
              (biprod.snd : C ⟶ U) ≫ (biprod.inr : U ⟶ C) = 𝟙 C).symm p
      have hf : (biprod.fst : C ⟶ I).f p = 0 := hI.eq_of_tgt _ _
      have hg : (biprod.snd : C ⟶ U).f p = 0 := hU.eq_of_tgt _ _
      simpa only [hf, hg, zero_comp, zero_add] using htotal
    exact hC.eq_of_src _ _
  · exact (coefficient_isZero q hq).eq_of_tgt _ _

private def x : CochainComplex.MaurerCartan (R := ℤ) (C := C) (A := A) where
  tau := τ
  isMC := degreeTwo_zero (HomComplex.δ 1 (1 + 1) τ + conv τ τ)

private lemma unitTau_coaugmentation :
    (HomComplex.Cochain.ofHom η).comp unitTau (zero_add 1) = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  simp only [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.zero_v]
  by_cases hp : p = -1
  · subst p
    have hq : q = 0 := by lia
    subst q
    rw [HomComplex.Cochain.single_v]
    have hzero : η.f (-1) ≫ (biprod.snd : C ⟶ U).f (-1) = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom (biprod.inl_snd : η ≫ (biprod.snd : C ⟶ U) = 0) (-1)
    rw [← Category.assoc, ← Category.assoc, hzero, zero_comp, zero_comp]
  · rw [HomComplex.Cochain.single_v_eq_zero _ _ _ _ _ hp, comp_zero]

private lemma τ_first : τ.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1) = 0 := by
  rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, second_first, HomComplex.Cochain.ofHom_zero,
    HomComplex.Cochain.comp_zero]
private lemma τ_second :
    τ.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1) = unitTau := by
  rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, second_second, HomComplex.Cochain.comp_id]

private lemma x_reduced : CochainComplex.IsReducedMaurerCartan η p₀ x := by
  refine ⟨?_, τ_first⟩
  change (HomComplex.Cochain.ofHom η).comp τ (zero_add 1) = 0
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain
      (HomComplex.Cochain.ofHom η) unitTau,
    unitTau_coaugmentation, HomComplex.Cochain.zero_comp]

private abbrev primitiveInput : C.X (-1) :=
  ((biprod.inr : U ⟶ C).f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ))
private def unitProbe (f : HomComplex.Cochain C I 1) : ℤ :=
  unitCoordinate.hom.hom ((f.v (-1) 0 (by decide)).hom primitiveInput)
private def probe (p : A ⟶ I) (f : HomComplex.Cochain C A 1) : ℤ :=
  unitProbe (f.comp (HomComplex.Cochain.ofHom p) (add_zero 1))
private lemma unitProbe_zero : unitProbe 0 = 0 := by simp [unitProbe]

private lemma unitProbe_tau : unitProbe unitTau = 1 := by
  have hprojection : (biprod.inr : U ⟶ C).f (-1) ≫ (biprod.snd : C ⟶ U).f (-1) =
      𝟙 (U.X (-1)) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom
        (biprod.inr_snd : (biprod.inr : U ⟶ C) ≫ (biprod.snd : C ⟶ U) = 𝟙 U) (-1)
  have hvalue : ((biprod.snd : C ⟶ U).f (-1)).hom primitiveInput =
      primitiveCoordinate.inv.hom (1 : ℤ) :=
    ConcreteCategory.congr_hom hprojection (primitiveCoordinate.inv.hom (1 : ℤ))
  change unitCoordinate.hom.hom (unitCoordinate.inv.hom
    (primitiveCoordinate.hom.hom (((biprod.snd : C ⟶ U).f (-1)).hom primitiveInput))) = 1
  rw [hvalue]
  have hu : primitiveCoordinate.hom.hom (primitiveCoordinate.inv.hom (1 : ℤ)) = 1 :=
    ConcreteCategory.congr_hom primitiveCoordinate.inv_hom_id (1 : ℤ)
  rw [hu]
  exact ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)

private lemma original_first : probe p₀ x.tau = 0 := by
  change unitProbe (τ.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1)) = 0
  rw [τ_first, unitProbe_zero]
private lemma original_second : probe p₁ x.tau = 1 := by
  change unitProbe (τ.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 1
  rw [τ_second, unitProbe_tau]

private abbrev y : CochainComplex.MaurerCartan (R := ℤ) (C := C) (A := A) :=
  x.map (𝟙 C) swap
private lemma y_tau : y.tau = τ.comp (HomComplex.Cochain.ofHom swap) (add_zero 1) := by
  simp only [y, CochainComplex.MaurerCartan.map_tau, HomComplex.Cochain.id_comp, x]
private lemma y_first :
    y.tau.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1) = unitTau := by
  rw [y_tau, HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, swap_first]
  exact τ_second
private lemma y_second : y.tau.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1) = 0 := by
  rw [y_tau, HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, swap_second]
  exact τ_first
private lemma mapped_first : probe p₀ y.tau = 1 := by
  change unitProbe (y.tau.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1)) = 1
  rw [y_first, unitProbe_tau]
private lemma mapped_second : probe p₁ y.tau = 0 := by
  change unitProbe (y.tau.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 0
  rw [y_second, unitProbe_zero]

/-- The original primitive input has coefficient value (0,1). -/
example : probe p₀ x.tau = 0 ∧ probe p₁ x.tau = 1 := ⟨original_first, original_second⟩
/-- The actual nonzero twist is reduced for the first augmentation. -/
example : CochainComplex.IsReducedMaurerCartan η p₀ x := x_reduced
/-- The augmentation-compatible algebra swap gives a reduced twist for the second projection. -/
example : CochainComplex.IsReducedMaurerCartan η p₁ y :=
  CochainComplex.IsReducedMaurerCartan.map x_reduced (𝟙 C) swap
    (Category.comp_id η) swap_second
/-- The transported primitive input has coefficient value (1,0). -/
example : probe p₀ y.tau = 1 ∧ probe p₁ y.tau = 0 := ⟨mapped_first, mapped_second⟩
/-- The first augmentation is wrong for the transported twist, since it reads one. -/
example : ¬ CochainComplex.IsReducedMaurerCartan η p₀ y := by
  intro h
  have hv := congrArg unitProbe h.2
  rw [y_first, unitProbe_tau, unitProbe_zero] at hv
  norm_num at hv
/-- The second augmentation is wrong for the original twist. -/
example : ¬ CochainComplex.IsReducedMaurerCartan η p₁ x := by
  intro h
  have hv := congrArg unitProbe h.2
  rw [τ_second, unitProbe_tau, unitProbe_zero] at hv
  norm_num at hv
/-- The original cochain is nonzero before any transport. -/
example : x.tau ≠ 0 := by
  intro h
  have hv := original_second
  change unitProbe (x.tau.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 1 at hv
  rw [h, HomComplex.Cochain.zero_comp, unitProbe_zero] at hv
  norm_num at hv
/-- The mapped cochain is nonzero before choosing an augmentation. -/
example : y.tau ≠ 0 := by
  intro h
  have hv := mapped_first
  change unitProbe (y.tau.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1)) = 1 at hv
  rw [h, HomComplex.Cochain.zero_comp, unitProbe_zero] at hv
  norm_num at hv

end MathlibExtTest.ReducedMaurerCartanTwoAugmentations
