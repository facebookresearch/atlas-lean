/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingConvolutionMonoid
import MathlibExt.Algebra.Homology.TwistingMaurerCartanLaws
import MathlibExt.CategoryTheory.DGSource.MonoidalPreadditive
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic

/-!
# Nonzero primitive Maurer–Cartan transport

The actual primitive coalgebra is `I ⊕ I[-1]`. Its primitive generator maps to
the coefficient coordinates `(1,2,3)` in the native limit of three unit monoids.
Primitive scaling by two and a coefficient transposition give coordinate four.
Two bundled transports with source scalings two and three give coordinates
eighteen and twelve when the two coefficient transpositions change order.

The coalgebra structures and morphisms, nonzero Maurer–Cartan cochain, and
coefficient monoid maps are constructed explicitly. The readouts use
`MaurerCartan.map_tau` and `MaurerCartan.map_comp` on these actual bundles.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex

namespace MathlibExtTest.TwistingPrimitiveMaurerCartanMap

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H
private abbrev Z : M := ModuleCat.of ℤ ℤ

local instance : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance : ∀ (W X Y Z : GradedObject ℤ M),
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

private instance : MonoidalPreadditive H where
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

private instance : ComonObj C where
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

private def scale (r : ℤ) : C ⟶ C := biprod.map (𝟙 I) (r • 𝟙 U)
private lemma scale_inr (r : ℤ) : (biprod.inr : U ⟶ C) ≫ scale r = (r • 𝟙 U) ≫ biprod.inr := by
  simp [scale]
private instance (r : ℤ) : IsComonHom (scale r) where
  hom_counit := by
    apply biprod.hom_ext' <;> simp [scale, counit]
  hom_comul := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, scale, biprod.inl_map, Category.id_comp,
        comul, biprod.inl_desc]
      rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      simp [scale]
    · simp only [← Category.assoc, scale_inr, Preadditive.zsmul_comp,
        comul, biprod.inr_desc, smul_add, Preadditive.add_comp, Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [scale, biprod.inl_map, biprod.inr_map, Category.id_comp,
        CategoryTheory.zsmul_tensorHom, CategoryTheory.tensorHom_zsmul,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_add]

private lemma scale_comp (r s : ℤ) : scale r ≫ scale s = scale (r * s) := by
  apply biprod.hom_ext'
  · simp [scale]
  · simp [scale, Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, mul_comm]

private abbrev diagram : Discrete (Fin 3) ⥤ Mon H := Discrete.functor (fun _ => Mon.mk I)
private abbrev underlying : Discrete (Fin 3) ⥤ H := diagram ⋙ Mon.forget H
private abbrev ordinaryCone : Cone underlying := limit.cone underlying
private abbrev ordinaryIsLimit : IsLimit ordinaryCone := limit.isLimit underlying
private abbrev monoidCone : Cone diagram := Mon.limitCone diagram ordinaryCone ordinaryIsLimit
private abbrev monoidIsLimit : IsLimit monoidCone :=
  Mon.limitConeIsLimit diagram ordinaryCone ordinaryIsLimit
private abbrev algebra : Mon H := monoidCone.pt
private abbrev A : H := algebra.X
private instance : MonObj A := algebra.mon
private abbrev projectionMon (i : Fin 3) : algebra ⟶ Mon.mk I := monoidCone.π.app ⟨i⟩
private abbrev projectionHom (i : Fin 3) : A ⟶ I := (projectionMon i).hom
private instance (i : Fin 3) : IsMonHom (projectionHom i) := (projectionMon i).isMonHom_hom

private def weights (i : Fin 3) : ℤ := (i.val : ℤ) + 1
private def valueCone : Cone underlying where
  pt := I
  π := Discrete.natTrans (fun j => weights j.as • 𝟙 I)
private def valueHom : I ⟶ A := limit.lift underlying valueCone
private lemma value_projection (i : Fin 3) : valueHom ≫ projectionHom i = weights i • 𝟙 I :=
  limit.lift_π valueCone ⟨i⟩

private abbrev unitCoordinate : I.X 0 ≅ Z := singleObjXSelf (ComplexShape.up ℤ) 0 Z
private abbrev primitiveCoordinate : U.X (-1) ≅ Z := singleObjXSelf (ComplexShape.up ℤ) (-1) Z
private def tau : HomComplex.Cochain C A 1 :=
  HomComplex.Cochain.single (p := -1) (q := 0)
    ((biprod.snd : C ⟶ U).f (-1) ≫ primitiveCoordinate.hom ≫
      unitCoordinate.inv ≫ valueHom.f 0) 1

private lemma scalar_degree_two_zero (f : HomComplex.Cochain C I 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp0 : p ≠ 0 := by omega
    have hpm : p ≠ -1 := by omega
    have hI := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) p hp0
    have hU := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) Z p hpm
    have hC : IsZero (C.X p) := by
      rw [IsZero.iff_id_eq_zero]
      have ht : 𝟙 (C.X p) =
          (biprod.fst : C ⟶ I).f p ≫ (biprod.inl : I ⟶ C).f p +
          (biprod.snd : C ⟶ U).f p ≫ (biprod.inr : U ⟶ C).f p := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
          HomologicalComplex.id_f] using HomologicalComplex.congr_hom
            (biprod.total : (biprod.fst : C ⟶ I) ≫ (biprod.inl : I ⟶ C) +
              (biprod.snd : C ⟶ U) ≫ (biprod.inr : U ⟶ C) = 𝟙 C).symm p
      have hf : (biprod.fst : C ⟶ I).f p = 0 := hI.eq_of_tgt _ _
      have hg : (biprod.snd : C ⟶ U).f p = 0 := hU.eq_of_tgt _ _
      simpa only [hf, hg, zero_comp, zero_add] using ht
    exact hC.eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ M) q hq).eq_of_tgt _ _

private lemma degree_two_zero (f : HomComplex.Cochain C A 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  let E := HomologicalComplex.eval M (ComplexShape.up ℤ) q
  have hlim := isLimitOfPreserves E ordinaryIsLimit
  apply hlim.hom_ext
  intro i
  have h := HomComplex.Cochain.congr_v
    (scalar_degree_two_zero (f.comp (HomComplex.Cochain.ofHom (projectionHom i.as)) (add_zero 2)))
    p q hpq
  simpa only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.zero_v, zero_comp] using h

private def mc : MaurerCartan (R := ℤ) (C := C) (A := A) where
  tau := tau
  isMC := degree_two_zero (HomComplex.δ 1 2 tau + conv tau tau)

private def probe (i : Fin 3) : HomComplex.Cochain C A 1 →ₗ[ℤ] ℤ :=
  ({ toFun := fun f => unitCoordinate.hom.hom
       ((f.v (-1) 0 (by decide) ≫ (projectionHom i).f 0).hom
         (((biprod.inr : U ⟶ C).f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ))))
     map_zero' := by simp
     map_add' := by intro f g; simp [HomComplex.Cochain.add_v] } :
    HomComplex.Cochain C A 1 →+ ℤ).toIntLinearMap

private lemma probe_tau (i : Fin 3) : probe i mc.tau = weights i := by
  have hp : (biprod.inr : U ⟶ C).f (-1) ≫ (biprod.snd : C ⟶ U).f (-1) =
      𝟙 (U.X (-1)) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom (biprod.inr_snd :
        (biprod.inr : U ⟶ C) ≫ (biprod.snd : C ⟶ U) = 𝟙 U) (-1)
  have hv : valueHom.f 0 ≫ (projectionHom i).f 0 = weights i • 𝟙 (I.X 0) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f] using HomologicalComplex.congr_hom (value_projection i) 0
  change unitCoordinate.hom.hom
    (((((biprod.snd : C ⟶ U).f (-1) ≫ primitiveCoordinate.hom ≫
        unitCoordinate.inv ≫ valueHom.f 0) ≫ (projectionHom i).f 0).hom)
        (((biprod.inr : U ⟶ C).f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ)))) = _
  simp only [ModuleCat.comp_apply, Category.assoc] at ⊢
  have hpin := ConcreteCategory.congr_hom hp (primitiveCoordinate.inv.hom (1 : ℤ))
  change ((biprod.snd : C ⟶ U).f (-1)).hom
    (((biprod.inr : U ⟶ C).f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ))) =
      primitiveCoordinate.inv.hom (1 : ℤ) at hpin
  rw [hpin, ConcreteCategory.congr_hom primitiveCoordinate.inv_hom_id]
  have hval := ConcreteCategory.congr_hom hv (unitCoordinate.inv.hom (1 : ℤ))
  rw [hval]
  simp

private def permCone (e : Fin 3 ≃ Fin 3) : Cone diagram where
  pt := algebra
  π := Discrete.natTrans (fun j => projectionMon (e j.as))
private def permMon (e : Fin 3 ≃ Fin 3) : algebra ⟶ algebra := monoidIsLimit.lift (permCone e)
private abbrev perm (e : Fin 3 ≃ Fin 3) : A ⟶ A := (permMon e).hom
private instance (e : Fin 3 ≃ Fin 3) : IsMonHom (perm e) := (permMon e).isMonHom_hom
private lemma perm_projection (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    perm e ≫ projectionHom i = projectionHom (e i) :=
  congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) (monoidIsLimit.fac (permCone e) ⟨i⟩)

private lemma mapped_probe (x : MaurerCartan (R := ℤ) (C := C) (A := A))
    (r : ℤ) (φ : A ⟶ A) [IsMonHom φ] (i j : Fin 3)
    (hφ : φ ≫ projectionHom i = projectionHom j) :
    probe i (x.map (scale r) φ).tau = r * probe j x.tau := by
  have hi := HomologicalComplex.congr_hom (scale_inr r) (-1)
  have hc := ConcreteCategory.congr_hom hi (primitiveCoordinate.inv.hom (1 : ℤ))
  have hp := HomologicalComplex.congr_hom hφ 0
  rw [MaurerCartan.map_tau]
  simp only [probe, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v]
  change unitCoordinate.hom.hom
    ((φ.f 0 ≫ (projectionHom i).f 0).hom
      ((x.tau.v (-1) 0 (by decide)).hom
        ((scale r).f (-1)
          (((biprod.inr : U ⟶ C).f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ)))))) = _
  rw [hp, hc]
  simp only [map_smul, HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_id, LinearMap.id_apply] <;> rfl

private abbrev swap01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
private abbrev swap02 : Fin 3 ≃ Fin 3 := Equiv.swap 0 2

example : mc.tau ≠ 0 := by
  intro h
  have hv := probe_tau 0
  rw [h, map_zero] at hv
  norm_num [weights] at hv
example : scale 2 ≠ 𝟙 C := by
  intro h
  have hv := mapped_probe mc 2 (𝟙 A) 0 0 (by simp)
  rw [h, MaurerCartan.map_id] at hv
  simp only [probe_tau] at hv
  norm_num [weights] at hv
example : perm swap01 ≠ 𝟙 A := by
  intro h
  have hp := perm_projection swap01 0
  rw [h, Category.id_comp] at hp
  have h₁ := value_projection 0
  have h₂ := value_projection 1
  rw [show projectionHom 0 = projectionHom 1 from hp] at h₁
  have hv := h₁.symm.trans h₂
  have hc := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hv 0)
    (unitCoordinate.inv.hom (1 : ℤ))
  norm_num [weights] at hc

example : probe 0 (mc.map (scale 2) (perm swap01)).tau = 4 := by
  rw [mapped_probe mc 2 (perm swap01) 0 1 (perm_projection swap01 0), probe_tau]
  norm_num [weights]
example :
    (mc.map (scale 2) (perm swap01)).map (scale 3) (perm swap02) =
      mc.map (scale 3 ≫ scale 2) (perm swap01 ≫ perm swap02) :=
  MaurerCartan.map_comp mc (scale 2) (perm swap01) (scale 3) (perm swap02)
example : probe 0 ((mc.map (scale 2) (perm swap01)).map (scale 3) (perm swap02)).tau = 18 := by
  rw [MaurerCartan.map_comp, scale_comp]
  have hp : (perm swap01 ≫ perm swap02) ≫ projectionHom 0 = projectionHom 2 := by
    rw [Category.assoc, perm_projection, perm_projection] <;> rfl
  rw [mapped_probe mc (3 * 2) (perm swap01 ≫ perm swap02) 0 2 hp, probe_tau]
  norm_num [weights]
example : probe 0 ((mc.map (scale 2) (perm swap02)).map (scale 3) (perm swap01)).tau = 12 := by
  rw [MaurerCartan.map_comp, scale_comp]
  have hp : (perm swap02 ≫ perm swap01) ≫ projectionHom 0 = projectionHom 1 := by
    rw [Category.assoc, perm_projection, perm_projection] <;> rfl
  rw [mapped_probe mc (3 * 2) (perm swap02 ≫ perm swap01) 0 1 hp, probe_tau]
  norm_num [weights]

end MathlibExtTest.TwistingPrimitiveMaurerCartanMap
