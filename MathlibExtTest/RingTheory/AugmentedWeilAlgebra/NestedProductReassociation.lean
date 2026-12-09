/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import all MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
meta import Mathlib.Tactic.NormNum

/-!
The chosen binary products over the common augmentation are compared in both
parenthesizations of three factors of orders one, two and three. The two maps
are evaluated on separate compatible elements, including mixed coefficients
in the higher-order factors.
-/

noncomputable section

open CategoryTheory Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.NestedProductReassociation

private abbrev A := TensorProduct.QW
private abbrev B := TensorProduct.QT
private abbrev C := tensorProduct ℚ B A
private abbrev AB := productWeil A B
private abbrev BC := productWeil B C
private abbrev Left := productWeil AB C
private abbrev Right := productWeil A BC
private abbrev F : AugmentedWeilAlgebra.{1} ℚ ⥤ CommAlgCat.{1} ℚ := forgetToCommAlgCat

private abbrev leftA : Left ⟶ A := productWeilFst AB C ≫ productWeilFst A B
private abbrev leftB : Left ⟶ B := productWeilFst AB C ≫ productWeilSnd A B
private abbrev leftC : Left ⟶ C := productWeilSnd AB C
private abbrev rightA : Right ⟶ A := productWeilFst A BC
private abbrev rightB : Right ⟶ B := productWeilSnd A BC ≫ productWeilFst B C
private abbrev rightC : Right ⟶ C := productWeilSnd A BC ≫ productWeilSnd B C

private def reassociate : Left ≅ Right where
  hom := (productWeilIsLimit A BC).lift
    (BinaryFan.mk leftA ((productWeilIsLimit B C).lift (BinaryFan.mk leftB leftC)))
  inv := (productWeilIsLimit AB C).lift
    (BinaryFan.mk ((productWeilIsLimit A B).lift (BinaryFan.mk rightA rightB)) rightC)
  hom_inv_id := by
    apply AugmentedWeilAlgebra.hom_ext
    apply AlgHom.ext
    rintro ⟨⟨⟨⟨a, b⟩, hab⟩, c⟩, hc⟩
    rfl
  inv_hom_id := by
    apply AugmentedWeilAlgebra.hom_ext
    apply AlgHom.ext
    rintro ⟨⟨a, ⟨⟨b, c⟩, hbc⟩⟩, ha⟩
    rfl

example : A.order = 1 ∧ B.order = 2 ∧ C.order = 3 ∧
    AB.order = 2 ∧ BC.order = 3 ∧ Left.order = 3 ∧ Right.order = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def entry (base coeff : ℚ) : A.carrier := ULift.up (base, fun _ ↦ coeff)
private def middleValue (base a b : ℚ) : B.carrier := entry base a ⊗ₜ[ℚ] entry 1 b
private def topValue (base a b c : ℚ) : C.carrier := middleValue base a b ⊗ₜ[ℚ] entry 1 c

private theorem middle_aug (base a b : ℚ) : B.augmentation (middleValue base a b) = base := by
  rw [middleValue, tensorProduct_augmentation_tmul]
  change base * 1 = base
  exact mul_one base

private theorem top_aug (base a b c : ℚ) : C.augmentation (topValue base a b c) = base := by
  rw [topValue, tensorProduct_augmentation_tmul, middle_aug]
  change base * 1 = base
  exact mul_one base

private def compatiblePair {X Y : AugmentedWeilAlgebra.{1} ℚ} (x : X.carrier) (y : Y.carrier)
    (h : X.augmentation x = Y.augmentation y) : (productWeil X Y).carrier :=
  ⟨(x, y), congrArg ULift.up h⟩

private def leftInput : Left.carrier := by
  let ab : AB.carrier := compatiblePair (entry 7 2) (middleValue 7 3 5) (middle_aug 7 3 5).symm
  exact compatiblePair ab (topValue 7 2 7 3) (top_aug 7 2 7 3).symm

private def rightInput : Right.carrier := by
  let bc : BC.carrier := compatiblePair (middleValue 11 2 (-7)) (topValue 11 5 2 (-4))
    ((middle_aug 11 2 (-7)).trans (top_aug 11 5 2 (-4)).symm)
  exact compatiblePair (entry 11 (-3)) bc (middle_aug 11 2 (-7)).symm

private abbrev coeffA := TensorProduct.tangentCoefficient
private abbrev coeffB := TensorProduct.detectMixed

private def coeffC : C.carrier →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp (_root_.TensorProduct.map coeffB coeffA)

private theorem middle_read (r a b : ℚ) : coeffB (middleValue r a b) = a * b := by
  simp only [middleValue, TensorProduct.detectMixed, LinearMap.comp_apply,
    _root_.TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul,
    smul_eq_mul]
  rfl

private theorem top_read (r a b c : ℚ) : coeffC (topValue r a b c) = (a * b) * c := by
  simp only [topValue, coeffC]
  rfl

private def readRight (x : Right.carrier) : ℚ × ℚ × ℚ × ℚ :=
  (Right.augmentation x, coeffA ((F.map rightA).hom x), coeffB ((F.map rightB).hom x),
    coeffC ((F.map rightC).hom x))

private def readLeft (x : Left.carrier) : ℚ × ℚ × ℚ × ℚ :=
  (Left.augmentation x, coeffA ((F.map leftA).hom x), coeffB ((F.map leftB).hom x),
    coeffC ((F.map leftC).hom x))

example : readRight ((F.map reassociate.hom).hom leftInput) = (7, 2, 15, 42) := by
  change (7, 2, coeffB (middleValue 7 3 5), coeffC (topValue 7 2 7 3)) = _
  rw [middle_read, top_read]
  norm_num

example : readLeft ((F.map reassociate.inv).hom rightInput) = (11, -3, -14, -40) := by
  change (11, -3, coeffB (middleValue 11 2 (-7)), coeffC (topValue 11 5 2 (-4))) = _
  rw [middle_read, top_read]
  norm_num

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.NestedProductReassociation
