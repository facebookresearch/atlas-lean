/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
meta import Mathlib.Tactic.NormNum

/-!
A quotient drops one of two left directions before tensoring with a third
square-zero direction. Products with the dropped direction vanish, while the
right direction and its product with the retained left direction survive.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorBimapKernel

private abbrev Q (n : ℕ) : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ n
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private abbrev A := Q 2
private abbrev B := Q 1
private abbrev S := tensorProduct ℚ A B
private abbrev T := tensorProduct ℚ B B
private def project : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 1
private abbrev quotient : A ⟶ B := finiteSquareZeroMap ℚ project

private def entry {r : ℕ} (a : ℚ) (v : Fin r → ℚ) : (Q r).carrier := ULift.up (a, v)
private theorem quotient_apply (z : A.carrier) :
    (F.map quotient).hom z = entry z.down.fst (fun _ ↦ z.down.snd 1) := by
  apply ULift.ext
  rw [finiteSquareZeroMap_apply]
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext j
    simp only [project, LinearMap.pi_apply, LinearMap.proj_apply]
    rfl

example : Function.Surjective (F.map quotient).hom := by
  intro z
  refine ⟨entry z.down.fst (fun _ ↦ z.down.snd 0), ?_⟩
  rw [quotient_apply]
  apply ULift.ext
  apply TrivSqZeroExt.ext
  · rfl
  · funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    rfl

private abbrev chosen (X Y : AugmentedWeilAlgebra.{0} ℚ) : (X ⨿ Y) ≅ tensorProduct ℚ X Y :=
  colimit.isoColimitCocone ⟨tensorProductCofan X Y, tensorProductIsBinaryCoproduct X Y⟩
private def bimap : S ⟶ T := (chosen A B).inv ≫ coprod.map quotient (𝟙 B) ≫ (chosen B B).hom

private theorem bimap_desc : bimap = tensorProductDesc
    (quotient ≫ tensorProductIncludeLeft ℚ B B) (tensorProductIncludeRight ℚ B B) := by
  apply tensorProduct_hom_ext
  · have h : tensorProductIncludeLeft ℚ A B ≫ (chosen A B).inv = coprod.inl :=
      colimit.isoColimitCocone_ι_inv
        ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩
        (Discrete.mk WalkingPair.left)
    have h' : coprod.inl ≫ (chosen B B).hom = tensorProductIncludeLeft ℚ B B :=
      colimit.isoColimitCocone_ι_hom
        ⟨tensorProductCofan B B, tensorProductIsBinaryCoproduct B B⟩
        (Discrete.mk WalkingPair.left)
    rw [bimap, ← Category.assoc, h, coprod.inl_map_assoc, h', tensorProductIncludeLeft_comp_desc]
  · have h : tensorProductIncludeRight ℚ A B ≫ (chosen A B).inv = coprod.inr :=
      colimit.isoColimitCocone_ι_inv
        ⟨tensorProductCofan A B, tensorProductIsBinaryCoproduct A B⟩
        (Discrete.mk WalkingPair.right)
    have h' : coprod.inr ≫ (chosen B B).hom = tensorProductIncludeRight ℚ B B :=
      colimit.isoColimitCocone_ι_hom
        ⟨tensorProductCofan B B, tensorProductIsBinaryCoproduct B B⟩
        (Discrete.mk WalkingPair.right)
    rw [bimap, ← Category.assoc, h, coprod.inr_map_assoc, Category.id_comp, h',
      tensorProductIncludeRight_comp_desc]

private theorem bimap_tmul (x : A.carrier) (y : B.carrier) :
    (F.map bimap).hom (x ⊗ₜ[ℚ] y) = ((F.map quotient).hom x : B.carrier) ⊗ₜ[ℚ] y := by
  rw [bimap_desc, tensorProductDesc_tmul]
  let z : B.carrier := (F.map quotient).hom x
  change ((z ⊗ₜ[ℚ] (1 : B.carrier)) * ((1 : B.carrier) ⊗ₜ[ℚ] y) :
    B.carrier ⊗[ℚ] B.carrier) = z ⊗ₜ[ℚ] y
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def tangent {r : ℕ} (i : Fin r) : (Q r).carrier →ₗ[ℚ] ℚ :=
  (LinearMap.proj i).comp ((TrivSqZeroExt.sndHom ℚ (Fin r → ℚ)).comp
    ULift.moduleEquiv.toLinearMap)
private def coefficient {r : ℕ} (f : (Q r).carrier →ₗ[ℚ] ℚ) :
    (Q r).carrier ⊗[ℚ] B.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map f (tangent 0))
private theorem coefficient_tmul {r : ℕ} (f : (Q r).carrier →ₗ[ℚ] ℚ)
    (x : (Q r).carrier) (y : B.carrier) :
    coefficient f (x ⊗ₜ[ℚ] y) = f x * tangent 0 y := by
  simp only [coefficient, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul]

private def dropped : A.carrier := entry 0 ![3, 0]
private def rightDirection : B.carrier := entry 0 ![5]
private def lost : S.carrier := dropped ⊗ₜ[ℚ] rightDirection

private theorem lost_read : coefficient (tangent (0 : Fin 2)) lost = 15 := by
  change coefficient (tangent (0 : Fin 2)) (dropped ⊗ₜ[ℚ] rightDirection) = _
  rw [coefficient_tmul]
  change (3 : ℚ) * 5 = 15
  norm_num

private theorem lost_image : (F.map bimap).hom lost = 0 := by
  change (F.map bimap).hom (dropped ⊗ₜ[ℚ] rightDirection) = 0
  rw [bimap_tmul, quotient_apply]
  change (0 : B.carrier) ⊗ₜ[ℚ] rightDirection = 0
  exact TensorProduct.zero_tmul _ _

example : ¬ Function.Injective (F.map quotient).hom := by
  intro hinj
  have h : (F.map quotient).hom dropped = (F.map quotient).hom 0 := by
    rw [quotient_apply, map_zero]
    rfl
  have hs := congrArg (tangent (0 : Fin 2)) (hinj h)
  exact (by decide : (3 : ℚ) ≠ 0) hs

/-- A nonzero mixed coefficient is actually killed by the chosen coproduct map. -/
example : ¬ Function.Injective (F.map bimap).hom := by
  intro hinj
  have h := hinj (lost_image.trans ((F.map bimap).hom.map_zero).symm)
  have h' := congrArg (coefficient (tangent (0 : Fin 2))) h
  exact (by decide : (15 : ℚ) ≠ 0) (lost_read.symm.trans (h'.trans (map_zero _)))

private def leftSample : A.carrier := entry 2 ![3, 7]
private def rightSample : B.carrier := entry 4 ![5]
private def sample : S.carrier := leftSample ⊗ₜ[ℚ] rightSample

/-- The retained mixed direction and the pure right direction are both still visible. -/
example : coefficient (tangent (0 : Fin 1)) ((F.map bimap).hom sample) = 35 ∧
    coefficient B.augmentation.toLinearMap ((F.map bimap).hom sample) = 10 ∧
    T.augmentation ((F.map bimap).hom sample) = 8 ∧ S.augmentation sample = 8 := by
  let left : B.carrier := entry leftSample.down.fst (fun _ ↦ leftSample.down.snd 1)
  have himage : (F.map bimap).hom sample = left ⊗ₜ[ℚ] rightSample := by
    change (F.map bimap).hom (leftSample ⊗ₜ[ℚ] rightSample) = _
    rw [bimap_tmul]
    exact congrArg (fun x : B.carrier ↦ x ⊗ₜ[ℚ] rightSample) (quotient_apply leftSample)
  have mixed : coefficient (tangent (0 : Fin 1)) (left ⊗ₜ[ℚ] rightSample) = 35 := by
    rw [coefficient_tmul]
    change (7 : ℚ) * 5 = 35
    norm_num
  have right : coefficient B.augmentation.toLinearMap (left ⊗ₜ[ℚ] rightSample) = 10 := by
    rw [coefficient_tmul]
    change (2 : ℚ) * 5 = 10
    norm_num
  have target : T.augmentation (left ⊗ₜ[ℚ] rightSample) = 8 := by
    rw [tensorProduct_augmentation_tmul]
    change (2 : ℚ) * 4 = 8
    norm_num
  have source : S.augmentation sample = 8 := by
    change S.augmentation (leftSample ⊗ₜ[ℚ] rightSample) = 8
    rw [tensorProduct_augmentation_tmul]
    change (2 : ℚ) * 4 = 8
    norm_num
  exact ⟨(congrArg (coefficient (tangent (0 : Fin 1))) himage).trans mixed,
    (congrArg (coefficient B.augmentation.toLinearMap) himage).trans right,
    (congrArg T.augmentation himage).trans target, source⟩

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorBimapKernel
