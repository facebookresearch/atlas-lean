/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Integer signs and the augmented zero twisting cochain

Two nonzero degree-one maps have coefficients 2 and 3. Their successive tensor maps
give -6 on an independently formed tensor, while the tensor of their composites gives 6.
The right degree-one map also gives -6 on a raw tensor with odd left source degree.

The canonical tensor unit supplies a concrete augmented monoid and coaugmented comonoid.
The zero cochain is constructed with its normalization and Maurer–Cartan proofs. Both
bundled unit maps retain the independently formed nonzero degree-zero coordinate 3.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex CochainComplex
open scoped TensorProduct

namespace TensorCochainTwistingSignedValueTests

private abbrev zRing : Ring ℤ := (inferInstance : CommRing ℤ).toRing
private abbrev zCommSemiring : CommSemiring ℤ :=
  (inferInstance : CommRing ℤ).toCommSemiring
private abbrev zSemiring : Semiring ℤ :=
  (inferInstance : CommRing ℤ).toCommSemiring.toSemiring
attribute [local instance] zRing zCommSemiring zSemiring

private abbrev V := ModuleCat.of ℤ ℤ
private abbrev M := ModuleCat.{0} ℤ

private abbrev zLinear : CategoryTheory.Linear ℤ M := ModuleCat.instLinear
attribute [local instance] zLinear
private abbrev G := GradedObject ℤ M
private abbrev H := CochainComplex M ℤ

local instance : ∀ X Y : G, GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance

local instance : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by
  intros
  infer_instance

local instance : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by
  intros
  infer_instance

local instance : ∀ X Y Z : G, GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intros
  infer_instance

local instance : ∀ X Y Z : G, GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intros
  infer_instance

local instance : ∀ W X Y Z : G, GradedObject.HasTensor₄ObjExt W X Y Z := by
  intros
  infer_instance

private abbrev K : H where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def scale (a : ℤ) : V ⟶ V := a • 𝟙 V

private abbrev step (a n : ℤ) : HomComplex.Cochain K K n :=
  HomComplex.Cochain.mk (fun _ _ _ => scale a)

private lemma step_comp_one (a m n : ℤ) :
    (step a m).comp (step 1 n) rfl = step a (m + n) := by
  apply HomComplex.Cochain.ext
  intro p q h
  rw [HomComplex.Cochain.comp_v (step a m) (step 1 n) rfl
    p (p + m) q rfl (by omega)]
  simp only [step, HomComplex.Cochain.mk_v, HomComplex.Cochain.mk,
    HomComplex.Cochain.v, scale, one_smul, Category.comp_id]

private lemma homId_comp_step (a n : ℤ) :
    (HomComplex.Cochain.ofHom (𝟙 K)).comp (step a n) (zero_add n) = step a n := by
  apply HomComplex.Cochain.ext
  intro p q h
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v]
  simp only [HomologicalComplex.id_f, Category.id_comp]

private abbrev T := HomologicalComplex.tensorObj K K
private abbrev first : HomComplex.Cochain T T 1 :=
  HomComplex.Cochain.tensorRightId (step 2 1) K
private abbrev second : HomComplex.Cochain T T 1 :=
  HomComplex.Cochain.tensor (step 1 0) (step 3 1)
private abbrev successive : HomComplex.Cochain T T 2 := first.comp second rfl
private abbrev direct : HomComplex.Cochain T T 2 :=
  HomComplex.Cochain.tensor ((step 2 1).comp (step 1 0) rfl)
    ((HomComplex.Cochain.ofHom (𝟙 K)).comp (step 3 1) (zero_add 1))

private abbrev i₀₀ := HomologicalComplex.ιTensorObj K K 0 0 0 rfl
private abbrev i₁₀ := HomologicalComplex.ιTensorObj K K 1 0 1 rfl
private abbrev i₁₁ := HomologicalComplex.ιTensorObj K K 1 1 2 rfl

private lemma tensor_step_ι (a b m n i j r s : ℤ) (hij : i + j = r)
    (hrs : r + (m + n) = s) :
    HomologicalComplex.ιTensorObj K K i j r hij ≫
        (HomComplex.Cochain.tensor (step a m) (step b n)).v r s hrs =
      (n * i).negOnePow • ((scale a ⊗ₘ scale b) ≫
        HomologicalComplex.ιTensorObj K K (i + m) (j + n) s (by omega)) := by
  rw [HomComplex.Cochain.tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
  simp only [step, HomComplex.Cochain.mk_v, HomComplex.Cochain.mk,
    HomComplex.Cochain.v, Linear.units_smul_comp]

private lemma first_ι :
    i₀₀ ≫ first.v 0 1 rfl = (scale 2 ⊗ₘ 𝟙 V) ≫ i₁₀ := by
  rw [HomComplex.Cochain.tensorRightId_v, HomComplex.Cochain.tensor_v,
    HomologicalComplex.ι_mapBifunctorDesc]
  simp only [step, HomComplex.Cochain.mk_v, HomComplex.Cochain.mk,
    HomComplex.Cochain.v, zero_mul, mul_zero, Int.negOnePow_zero, one_smul]
  change (scale 2 ⊗ₘ (HomComplex.Cochain.ofHom (𝟙 K)).v 0 0 rfl) ≫ i₁₀ =
    (scale 2 ⊗ₘ 𝟙 V) ≫ i₁₀
  have hId : (HomComplex.Cochain.ofHom (𝟙 K)).v 0 0 rfl = 𝟙 V :=
    HomComplex.Cochain.ofHom_v (𝟙 K) 0
  rw [hId]

private lemma second_ι :
    i₁₀ ≫ second.v 1 2 rfl = -((𝟙 V ⊗ₘ scale 3) ≫ i₁₁) := by
  have h := tensor_step_ι 1 3 0 1 1 0 1 2 rfl rfl
  change i₁₀ ≫ second.v 1 2 rfl =
    (1 : ℤ).negOnePow • ((scale 1 ⊗ₘ scale 3) ≫ i₁₁) at h
  simpa only [one_mul, Int.negOnePow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_smul, scale, one_smul] using h

private lemma successive_ι :
    i₀₀ ≫ successive.v 0 2 rfl = -((scale 2 ⊗ₘ scale 3) ≫ i₁₁) := by
  calc
    i₀₀ ≫ successive.v 0 2 rfl = (i₀₀ ≫ first.v 0 1 rfl) ≫ second.v 1 2 rfl := by
      rw [HomComplex.Cochain.comp_v first second rfl 0 1 2 rfl rfl, Category.assoc]
    _ = (scale 2 ⊗ₘ 𝟙 V) ≫ (i₁₀ ≫ second.v 1 2 rfl) := by
      rw [first_ι, Category.assoc]
    _ = -(((scale 2 ⊗ₘ 𝟙 V) ≫ (𝟙 V ⊗ₘ scale 3)) ≫ i₁₁) := by
      rw [second_ι, Preadditive.comp_neg, Category.assoc]
    _ = -((scale 2 ⊗ₘ scale 3) ≫ i₁₁) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

private lemma direct_ι :
    i₀₀ ≫ direct.v 0 2 rfl = (scale 2 ⊗ₘ scale 3) ≫ i₁₁ := by
  dsimp only [direct]
  rw [step_comp_one, homId_comp_step]
  change i₀₀ ≫ (HomComplex.Cochain.tensor (step 2 1) (step 3 1)).v 0 2 rfl =
    (scale 2 ⊗ₘ scale 3) ≫ i₁₁
  have h := tensor_step_ι 2 3 1 1 0 0 0 2 rfl rfl
  change i₀₀ ≫ (HomComplex.Cochain.tensor (step 2 1) (step 3 1)).v 0 2 rfl =
    (0 : ℤ).negOnePow • ((scale 2 ⊗ₘ scale 3) ≫ i₁₁) at h
  simpa only [Int.negOnePow_zero, one_smul] using h

private def multiply : V ⊗ V ⟶ V :=
  ModuleCat.ofHom (TensorProduct.lid ℤ ℤ).toLinearMap

private lemma multiply_tmul (a b : ℤ) : multiply.hom (a ⊗ₜ[ℤ] b) = a * b := by
  change (TensorProduct.lid ℤ ℤ) (a ⊗ₜ[ℤ] b) = a * b
  exact TensorProduct.lid_tmul b a

private def detector : T.X 2 ⟶ V :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor M) (c := ComplexShape.up ℤ)
    (fun i j _ => if i = 1 ∧ j = 1 then multiply else 0)

private lemma detector_ι : i₁₁ ≫ detector = multiply := by
  simp [detector, HomologicalComplex.ι_mapBifunctorDesc]

private lemma tensor_value (a b : ℤ) :
    ((scale a ⊗ₘ scale b) ≫ multiply).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = a * b := by
  change multiply.hom ((scale a ⊗ₘ scale b) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = a * b
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  simp [scale, multiply_tmul]
  exact multiply_tmul a b

private def input : T.X 0 := i₀₀.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
private def oddInput : T.X 1 := i₁₀.hom ((2 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
private def probe (f : HomComplex.Cochain T T 2) : ℤ :=
  detector.hom ((f.v 0 2 rfl).hom input)
private def oddProbe : ℤ := detector.hom ((second.v 1 2 rfl).hom oddInput)

private lemma successive_value : probe successive = -6 := by
  have hc : (i₀₀ ≫ successive.v 0 2 rfl) ≫ detector =
      -((scale 2 ⊗ₘ scale 3) ≫ multiply) := by
    rw [successive_ι, Preadditive.neg_comp, Category.assoc, detector_ι]
  have hv := ConcreteCategory.congr_hom hc ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply] at hv
  change probe successive =
    -((scale 2 ⊗ₘ scale 3) ≫ multiply).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) at hv
  exact hv.trans (by rw [tensor_value]; norm_num)

private lemma direct_value : probe direct = 6 := by
  have hc : (i₀₀ ≫ direct.v 0 2 rfl) ≫ detector =
      (scale 2 ⊗ₘ scale 3) ≫ multiply := by
    rw [direct_ι, Category.assoc, detector_ι]
  have hv := ConcreteCategory.congr_hom hc ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
  simp only [ConcreteCategory.comp_apply] at hv
  change probe direct =
    ((scale 2 ⊗ₘ scale 3) ≫ multiply).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) at hv
  exact hv.trans (by rw [tensor_value]; norm_num)

private lemma odd_value : oddProbe = -6 := by
  have hc : (i₁₀ ≫ second.v 1 2 rfl) ≫ detector =
      -((𝟙 V ⊗ₘ scale 3) ≫ multiply) := by
    rw [second_ι, Preadditive.neg_comp, Category.assoc, detector_ι]
  have hv := ConcreteCategory.congr_hom hc ((2 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply] at hv
  change oddProbe = -multiply.hom ((𝟙 V ⊗ₘ scale 3) ((2 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) at hv
  exact hv.trans (by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    norm_num [scale, multiply_tmul])

example : probe successive = -6 ∧ probe direct = 6 := ⟨successive_value, direct_value⟩

example : successive = (-1 : ℤˣ) • direct := by
  have h := HomComplex.Cochain.tensor_comp_tensor (step 2 1) (step 1 0)
    (HomComplex.Cochain.ofHom (𝟙 K)) (step 3 1)
  change successive = (1 : ℤ).negOnePow • direct at h
  simpa only [Int.negOnePow_one] using h

example : successive ≠ direct := by
  intro h
  have hv := congrArg probe h
  rw [successive_value, direct_value] at hv
  norm_num at hv

example : input ≠ 0 := by
  intro h
  have hv := direct_value
  change detector.hom ((direct.v 0 2 rfl).hom input) = 6 at hv
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

example : oddProbe = -6 ∧ oddProbe ≠ 6 := by
  rw [odd_value]
  norm_num

private abbrev I : H := 𝟙_ H
private instance : ComonObj I := ComonObj.instTensorUnit H
private abbrev unitCoordinate : I.X 0 ≅ V := singleObjXSelf (ComplexShape.up ℤ) 0 V
private def unitPoint (n : ℤ) : I.X 0 := unitCoordinate.inv.hom n

private def zeroTwisting : TwistingCochain (R := ℤ) (C := I) (A := I) where
  tau := 0
  coaug := 𝟙 I
  aug := 𝟙 I
  coaug_isComonHom := by infer_instance
  aug_isMonHom := by infer_instance
  coaug_vanish := by rw [HomComplex.Cochain.comp_zero]
  aug_vanish := by rw [HomComplex.Cochain.zero_comp]
  maurer_cartan := by rw [HomComplex.δ_zero, conv_zero_left, zero_add]

example : unitPoint 3 ≠ 0 := by
  intro h
  have hv := congrArg unitCoordinate.hom.hom h
  simp only [unitPoint, unitCoordinate.inv_hom_id_apply, map_zero] at hv
  norm_num at hv

example : unitCoordinate.hom.hom ((zeroTwisting.coaugHom.hom.f 0).hom (unitPoint 3)) = 3 := by
  rw [TwistingCochain.coaugHom_hom]
  change unitCoordinate.hom.hom (unitPoint 3) = 3
  exact unitCoordinate.inv_hom_id_apply 3

example : unitCoordinate.hom.hom ((zeroTwisting.augHom.hom.f 0).hom (unitPoint 3)) = 3 := by
  rw [TwistingCochain.augHom_hom]
  change unitCoordinate.hom.hom (unitPoint 3) = 3
  exact unitCoordinate.inv_hom_id_apply 3

example : (zeroTwisting.tau.v 0 1 rfl).hom (unitPoint 3) = 0 := by
  simp only [zeroTwisting, HomComplex.Cochain.zero_v, ModuleCat.hom_zero, LinearMap.zero_apply]

example : (HomComplex.Cochain.ofHom zeroTwisting.coaug).comp zeroTwisting.tau
      (zero_add 1) = 0 ∧
    zeroTwisting.tau.comp (HomComplex.Cochain.ofHom zeroTwisting.aug) (add_zero 1) = 0 :=
  ⟨zeroTwisting.coaug_vanish, zeroTwisting.aug_vanish⟩

example : HomComplex.δ 1 (1 + 1) zeroTwisting.tau +
    conv zeroTwisting.tau zeroTwisting.tau = 0 := zeroTwisting.maurer_cartan

end TensorCochainTwistingSignedValueTests
