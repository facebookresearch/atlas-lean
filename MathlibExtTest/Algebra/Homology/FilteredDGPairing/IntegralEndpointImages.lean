/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.FilteredDGPairing.EndpointWindowProduct
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A signed integral endpoint product over ℤ/6

The coefficient category is `ModuleCat ℤ`. Put `V=(ℤ/6)²` in cochain
degree minus one and `ℤ/6` in degree minus two. The determinant gives
the actual DG pairing. The input filtration begins at cut one and the
output at cut two; their bottom cochain objects are zero.

The constructed products on cohomology images, restriction kernels and
native endpoint windows decode to the original determinant. The ordered
basis products are 1 and -1, both nonzero. Doubling the first filtered
input and the filtered output gives an actual nonidentity coefficient
square and its native endpoint-product naturality.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.MonoidalCategory CategoryTheory.Abelian.SpectralObject
open HomologicalComplex.DGCochainPairing HomologicalComplex.DGCochainPairing.Filtered
open scoped TensorProduct

namespace MathlibExtTest.IntegralFilteredDGEndpointImages

private abbrev R := ZMod 6
private abbrev V := Fin 2 → R
private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ V
private abbrev B : C := ModuleCat.of ℤ R
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c (-1)).obj A
private abbrev M : CochainComplex C ℤ := (HomologicalComplex.single C c (-2)).obj B
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero

private def determinantBilinear : V →ₗ[ℤ] V →ₗ[ℤ] R :=
  LinearMap.mk₂ ℤ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intro x x' y; simp only [Pi.add_apply]; ring)
    (by intro r x y; simp only [Pi.smul_apply, smul_mul_assoc, smul_sub])
    (by intro x y y'; simp only [Pi.add_apply]; ring)
    (by intro r x y; simp only [Pi.smul_apply, mul_smul_comm, smul_sub])

private abbrev determinant : A ⊗ A ⟶ B :=
  ModuleCat.ofHom (TensorProduct.lift determinantBilinear)

private def P : Degreewise K K M where
  pair n m := if h : n = -1 ∧ m = -1 then
    ((HomologicalComplex.singleObjXIsoOfEq c (-1) A n h.1).hom ⊗ₘ
      (HomologicalComplex.singleObjXIsoOfEq c (-1) A m h.2).hom) ≫ determinant ≫
      (HomologicalComplex.singleObjXIsoOfEq c (-2) B (n + m) (by omega)).inv
    else 0
  leibniz n m := by
    simp only [HomologicalComplex.single_obj_d, comp_zero,
      MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
      zero_comp, smul_zero, add_zero]

private abbrev twoStage (L : CochainComplex C ℤ) : Fin 2 ⥤ CochainComplex C ℤ :=
  mk₁ (0 : O ⟶ L)

private lemma twoStage_mono (L : CochainComplex C ℤ) {i j : Fin 2} (f : i ⟶ j) :
    Mono ((twoStage L).map f) := by
  fin_cases i <;> fin_cases j
  · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_zero : IsZero O).eq_of_tgt _ _⟩
  · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_zero : IsZero O).eq_of_tgt _ _⟩
  · exact False.elim (by have h := leOfHom f; omega)
  · have hf : f = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
    rw [hf, Functor.map_id]
    infer_instance

private def stage (w : ℤ) (a : EInt) : Fin 2 := if a < (w : EInt) then 0 else 1

private lemma stage_monotone (w : ℤ) : Monotone (stage w) := by
  intro a b hab
  by_cases ha : a < (w : EInt)
  · rw [show stage w a = 0 by simp only [stage, if_pos ha]]
    exact Fin.zero_le _
  · have hb : ¬ b < (w : EInt) := fun h => ha (lt_of_le_of_lt hab h)
    simp only [stage, if_neg ha, if_neg hb, le_refl]

private def stageFunctor (w : ℤ) : EInt ⥤ Fin 2 where
  obj := stage w
  map f := homOfLE (stage_monotone w (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev stepFiltration (L : CochainComplex C ℤ) (w : ℤ) :
    EInt ⥤ CochainComplex C ℤ := stageFunctor w ⋙ twoStage L

private lemma stage_top (w : ℤ) : stage w ⊤ = 1 := by
  simp only [stage, if_neg (not_lt.mpr (le_top : (w : EInt) ≤ ⊤))]

private lemma stage_bot (w : ℤ) : stage w ⊥ = 0 := by simp [stage]

private lemma stage_low (w a : ℤ) (ha : a < w) : stage w (a : EInt) = 0 := by
  simp only [stage, if_pos (WithBotTop.coe_lt_coe.mpr ha)]

private lemma stage_high (w a : ℤ) (ha : w ≤ a) : stage w (a : EInt) = 1 := by
  simp only [stage, if_neg (not_lt.mpr (WithBotTop.coe_le_coe.mpr ha))]

private lemma step_mono (L : CochainComplex C ℤ) (w : ℤ)
    {i j : EInt} (f : i ⟶ j) : Mono ((stepFiltration L w).map f) :=
  twoStage_mono L ((stageFunctor w).map f)

private lemma step_bottom_zero (L : CochainComplex C ℤ) (w : ℤ) :
    IsZero ((stepFiltration L w).obj ⊥) := by
  simpa only [stepFiltration, Functor.comp_obj, stageFunctor, stage_bot] using
    (HomologicalComplex.isZero_zero : IsZero O)

private lemma step_low_zero (L : CochainComplex C ℤ) (w a : ℤ) (ha : a < w) :
    IsZero ((stepFiltration L w).obj (a : EInt)) := by
  simpa only [stepFiltration, Functor.comp_obj, stageFunctor, stage_low w a ha] using
    (HomologicalComplex.isZero_zero : IsZero O)

private lemma step_high_isIso (L : CochainComplex C ℤ) (w a : ℤ) (ha : w ≤ a) :
    IsIso ((stepFiltration L w).map
      (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) := by
  let T := stageFunctor w
  let f := homOfLE (show (a : EInt) ≤ ⊤ from le_top)
  have he : T.obj (a : EInt) = T.obj ⊤ := by
    change stage w (a : EInt) = stage w ⊤
    rw [stage_high w a ha, stage_top]
  letI : IsIso (T.map f) := by
    rw [show T.map f = eqToHom he from Subsingleton.elim _ _]
    infer_instance
  change IsIso ((twoStage L).map (T.map f))
  infer_instance

private abbrev F := stepFiltration K 1
private abbrev H := stepFiltration M 2
private abbrev hF {i j : EInt} (f : i ⟶ j) : Mono (F.map f) := step_mono K 1 f
private abbrev hH {i j : EInt} (f : i ⟶ j) : Mono (H.map f) := step_mono M 2 f
private abbrev hbotF : IsZero (F.obj ⊥) := step_bottom_zero K 1
private abbrev hbotH : IsZero (H.obj ⊥) := step_bottom_zero M 2

private def D : Filtered F F H where
  total := P
  filtration a b n m := by
    by_cases ha : a < 1
    · have hf : F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) = 0 :=
        (step_low_zero K 1 a ha).eq_of_src _ _
      have hf' := HomologicalComplex.congr_hom hf n
      simp only [HomologicalComplex.zero_f] at hf'
      rw [hf', MonoidalPreadditive.zero_tensor, zero_comp]
    · by_cases hb : b < 1
      · have hf : F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)) = 0 :=
          (step_low_zero K 1 b hb).eq_of_src _ _
        have hf' := HomologicalComplex.congr_hom hf m
        simp only [HomologicalComplex.zero_f] at hf'
        rw [hf', MonoidalPreadditive.tensor_zero, zero_comp]
      · let f := H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))
        letI : IsIso f := step_high_isIso M 2 (a + b) (by omega)
        have hπ : cokernel.π f = 0 := zero_of_epi_comp f (cokernel.condition f)
        have hπ' := HomologicalComplex.congr_hom hπ (n + m)
        simp only [HomologicalComplex.zero_f] at hπ'
        rw [hπ', comp_zero]

private abbrev xSelf := HomologicalComplex.singleObjXSelf c (-1) A
private abbrev ySelf := HomologicalComplex.singleObjXSelf c (-2) B
private abbrev xCycles := HomologicalComplex.singleObjCyclesSelfIso c (-1) A
private abbrev yCycles := HomologicalComplex.singleObjCyclesSelfIso c (-2) B
private abbrev xHomology := HomologicalComplex.singleObjHomologySelfIso c (-1) A
private abbrev yHomology := HomologicalComplex.singleObjHomologySelfIso c (-2) B

private lemma component_coordinate :
    (xSelf.inv ⊗ₘ xSelf.inv) ≫ P.pairAt (-1) (-1) (-2) (by decide) ≫ ySelf.hom =
      determinant := by
  rw [Degreewise.pairAt_sum]
  change (xSelf.inv ⊗ₘ xSelf.inv) ≫
    ((xSelf.hom ⊗ₘ xSelf.hom) ≫ determinant ≫ ySelf.inv) ≫ ySelf.hom = _
  simp [Category.assoc, tensorHom_comp_tensorHom_assoc]

private lemma cycles_coordinate :
    (xCycles.inv ⊗ₘ xCycles.inv) ≫ P.cycleProductAt (-1) (-1) (-2) (by decide) ≫
        yCycles.hom = determinant := by
  rw [HomologicalComplex.singleObjCyclesSelfIso_hom, Degreewise.cycleProductAt_i_assoc,
    tensorHom_comp_tensorHom_assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  exact component_coordinate

private lemma cohomology_coordinate :
    (xHomology.inv ⊗ₘ xHomology.inv) ≫ P.homologyProductAt (-1) (-1) (-2) (by decide) ≫
        yHomology.hom = determinant := by
  rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
    ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
    ← tensorHom_comp_tensorHom_assoc, Degreewise.homologyProductAt_π_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  exact cycles_coordinate

private instance : IsIso (cohomologyToTotal F (-1) 1) := by
  letI := step_high_isIso K 1 1 le_rfl
  dsimp only [cohomologyToTotal]
  infer_instance

private abbrev imageClass : A ⟶ cohomologyImage F (-1) 1 :=
  xHomology.inv ≫ inv (cohomologyToTotal F (-1) 1) ≫
    Abelian.factorThruImage (cohomologyToTotal F (-1) 1)

private abbrev imageDecode : cohomologyImage H (-2) 2 ⟶ B :=
  Abelian.image.ι (cohomologyToTotal H (-2) 2) ≫ yHomology.hom

private lemma imageClass_inclusion :
    imageClass ≫ Abelian.image.ι (cohomologyToTotal F (-1) 1) = xHomology.inv := by
  simp only [imageClass, Category.assoc, Abelian.image.fac, IsIso.inv_hom_id, Category.comp_id]

private lemma image_product_coordinate :
    (imageClass ⊗ₘ imageClass) ≫ D.cohomologyImageProduct hH 1 1 (-1) (-1) (-2) (by decide) ≫
        imageDecode = determinant := by
  dsimp only [imageDecode]
  rw [cohomologyImageProduct_inclusion_assoc, tensorHom_comp_tensorHom_assoc,
    imageClass_inclusion, imageClass_inclusion]
  exact cohomology_coordinate

private abbrev kernelClass : A ⟶ kernel (cohomologyRestriction F (-1) 1) :=
  imageClass ≫ (cohomologyImageKernelIso F hF (-1) 1).hom

private abbrev kernelDecode : kernel (cohomologyRestriction H (-2) 2) ⟶ B :=
  kernel.ι (cohomologyRestriction H (-2) 2) ≫ yHomology.hom

private lemma kernel_product_coordinate :
    (kernelClass ⊗ₘ kernelClass) ≫
      D.cohomologyKernelProduct hF hF hH 1 1 (-1) (-1) (-2) (by decide) ≫
        kernelDecode = determinant := by
  dsimp only [kernelDecode]
  rw [cohomologyKernelProduct_inclusion_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [kernelClass, Category.assoc, cohomologyImageKernelIso_inclusion,
    imageClass_inclusion]
  exact cohomology_coordinate

private lemma lower_decode_zero :
    cohomologyImageStep H (-2) 1 2 (by decide) ≫ imageDecode = 0 := by
  apply (cancel_epi (Abelian.factorThruImage (cohomologyToTotal H (-2) 1))).1
  have hz : IsZero ((H.obj (1 : EInt)).homology (-2)) := by
    have hzero : 𝟙 (H.obj (1 : EInt)) = 0 := (step_low_zero M 2 1 (by decide)).eq_of_src _ _
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
      hzero, HomologicalComplex.homologyMap_zero]
  exact hz.eq_of_src _ _

private abbrev gradedDecode : cohomologyImageQuotient H (-2) 1 2 (by decide) ⟶ B :=
  cokernel.desc (cohomologyImageStep H (-2) 1 2 (by decide)) imageDecode lower_decode_zero

private lemma gradedDecode_projection :
    cokernel.π (cohomologyImageStep H (-2) 1 2 (by decide)) ≫ gradedDecode = imageDecode :=
  cokernel.π_desc _ _ _

private abbrev X := ofMonicComplexDiagram F hF
private abbrev Y := ofMonicComplexDiagram H hH
private abbrev cut01 : (0 : EInt) ≤ 1 := by decide
private abbrev cut12 : (1 : EInt) ≤ 2 := by decide

private abbrev windowClass : A ⟶ X.stableIntervalObj (-1) cut01 :=
  imageClass ≫ (endpointImageIso F hF hbotF (-1) 1).inv ≫
    X.stableIntervalImageToStable (-1) cut01

private abbrev windowDecode : Y.stableIntervalObj (-2) cut12 ⟶ B :=
  (endpointGradedIso H hH hbotH (-2) 1 2 (by decide)).hom ≫ gradedDecode

private abbrev windowProduct :=
  D.nativeEndpointProduct hF hF hH hbotF hbotF hbotH 0 1 0 1 1 2 (-1) (-1) (-2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma windowClass_comparison :
    windowClass ≫ (endpointGradedIso F hF hbotF (-1) 0 1 (by decide)).hom =
      imageClass ≫ cokernel.π (cohomologyImageStep F (-1) 0 1 (by decide)) := by
  simp only [windowClass, Category.assoc, endpointGradedIso_projection,
    Iso.inv_hom_id_assoc]

private lemma endpoint_product_coordinate :
    (windowClass ⊗ₘ windowClass) ≫ windowProduct ≫ windowDecode = determinant := by
  dsimp only [windowProduct, windowDecode]
  rw [nativeEndpointProduct_comparison_assoc, tensorHom_comp_tensorHom_assoc,
    windowClass_comparison, windowClass_comparison, ← tensorHom_comp_tensorHom_assoc,
    Category.assoc, cohomologyImageGradedProduct_projection_assoc,
    gradedDecode_projection]
  rw [cohomologyImageUpperProduct, cohomologyImageStep_self, Category.comp_id]
  exact image_product_coordinate

private abbrev imageReadout := (imageClass ⊗ₘ imageClass) ≫
  D.cohomologyImageProduct hH 1 1 (-1) (-1) (-2) (by decide) ≫ imageDecode
private abbrev kernelReadout := (kernelClass ⊗ₘ kernelClass) ≫
  D.cohomologyKernelProduct hF hF hH 1 1 (-1) (-1) (-2) (by decide) ≫ kernelDecode
private abbrev endpointReadout := (windowClass ⊗ₘ windowClass) ≫ windowProduct ≫ windowDecode
private abbrev e₀ : V := fun i => if i = 0 then 1 else 0
private abbrev e₁ : V := fun i => if i = 1 then 1 else 0

example : imageReadout.hom (e₀ ⊗ₜ[ℤ] e₁) = (1 : R) := by
  rw [image_product_coordinate]
  rfl

example : kernelReadout.hom (e₀ ⊗ₜ[ℤ] e₁) = (1 : R) := by
  rw [kernel_product_coordinate]
  rfl

example : endpointReadout.hom (e₀ ⊗ₜ[ℤ] e₁) = (1 : R) := by
  rw [endpoint_product_coordinate]
  rfl

example : endpointReadout.hom (e₁ ⊗ₜ[ℤ] e₀) = (-1 : R) := by
  rw [endpoint_product_coordinate]
  rfl

example : endpointReadout.hom (e₀ ⊗ₜ[ℤ] e₁) ≠ 0 ∧
    endpointReadout.hom (e₁ ⊗ₜ[ℤ] e₀) ≠ 0 := by
  rw [endpoint_product_coordinate]
  change (1 : R) ≠ 0 ∧ (-1 : R) ≠ 0
  decide

example : endpointReadout.hom (e₀ ⊗ₜ[ℤ] e₁) +
    endpointReadout.hom (e₁ ⊗ₜ[ℤ] e₀) = 0 := by
  rw [endpoint_product_coordinate]
  change (1 : R) + (-1 : R) = 0
  exact add_neg_cancel _

example : endpointReadout.hom (e₀ ⊗ₜ[ℤ] e₁) -
    endpointReadout.hom (e₁ ⊗ₜ[ℤ] e₀) ≠ 0 := by
  rw [endpoint_product_coordinate]
  change (1 : R) - (-1 : R) ≠ 0
  decide

example : (((-1 : ℤ) * (-1)).negOnePow : ℤ) = -1 := by norm_num

private abbrev α : F ⟶ F := 𝟙 F + 𝟙 F
private abbrev γ : H ⟶ H := 𝟙 H + 𝟙 H

private lemma double_compatible : D.Compatible D α (𝟙 F) γ := by
  intro n m
  simp [α, γ, NatTrans.add_app, HomologicalComplex.add_f,
    MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]

example : α ≠ 𝟙 F := by
  intro h
  have hc := congrArg (fun η : F ⟶ F => (η.app ⊤).f (-1)) h
  have hv := congrArg (fun f : A ⟶ A => f.hom e₀) hc
  have hv₀ := congrArg (fun x : V => x 0) hv
  change (1 : R) + 1 = 1 at hv₀
  exact (by decide : (1 : R) + 1 ≠ 1) hv₀

example :
    ((ofMonicComplexDiagramMap hF hF α).stableIntervalMap (-1) cut01 ⊗ₘ
      (ofMonicComplexDiagramMap hF hF (𝟙 F)).stableIntervalMap (-1) cut01) ≫ windowProduct =
      windowProduct ≫ (ofMonicComplexDiagramMap hH hH γ).stableIntervalMap (-2) cut12 :=
  double_compatible.nativeEndpointProduct hF hF hH hF hF hH hbotF hbotF hbotH hbotF hbotF hbotH
    0 1 0 1 1 2 (-1) (-1) (-2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end MathlibExtTest.IntegralFilteredDGEndpointImages
