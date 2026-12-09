/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import all MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.NormNum

/-!
Two rank-one tangent directions embed into different higher-rank square-zero algebras.
The induced coproduct map retains distinct nonzero mixed coordinates, and the map
induced by the two coordinate retractions reads a mixed coefficient on a separate tensor.
-/

noncomputable section

open CategoryTheory Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorBimapSplitInjective

private abbrev Q (n : ℕ) : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ n
private abbrev F : AugmentedWeilAlgebra.{1} ℚ ⥤ CommAlgCat.{1} ℚ := forgetToCommAlgCat
private abbrev A := Q 1
private abbrev B := Q 2
private abbrev C := Q 3

private def leftDirections : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun i ↦ (![1, 2] i : ℚ) • LinearMap.proj 0

private def rightDirections : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi fun i ↦ (![0, 1, -1] i : ℚ) • LinearMap.proj 0

private def readLeft : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 0

private def readRight : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 1

private abbrev insertLeft : A ⟶ B := finiteSquareZeroMap ℚ leftDirections
private abbrev insertRight : A ⟶ C := finiteSquareZeroMap ℚ rightDirections
private abbrev retractLeft : B ⟶ A := finiteSquareZeroMap ℚ readLeft
private abbrev retractRight : C ⟶ A := finiteSquareZeroMap ℚ readRight

private theorem left_split : insertLeft ≫ retractLeft = 𝟙 A := by
  rw [← finiteSquareZeroMap_comp, ← finiteSquareZeroMap_id]
  congr 1
  apply LinearMap.ext
  intro x
  funext i
  change (1 : ℚ) * x 0 = x i
  rw [one_mul, Subsingleton.elim i 0]

private theorem right_split : insertRight ≫ retractRight = 𝟙 A := by
  rw [← finiteSquareZeroMap_comp, ← finiteSquareZeroMap_id]
  congr 1
  apply LinearMap.ext
  intro x
  funext i
  change (1 : ℚ) * x 0 = x i
  rw [one_mul, Subsingleton.elim i 0]

private theorem underlyingInjective {X Y : AugmentedWeilAlgebra.{1} ℚ} {f : X ⟶ Y}
    {r : Y ⟶ X} (split : f ≫ r = 𝟙 X) : Function.Injective (F.map f).hom := by
  apply Function.LeftInverse.injective (g := (F.map r).hom)
  intro z
  exact congrArg (fun t : X ⟶ X ↦ (F.map t).hom z) split

example : Function.Injective (F.map insertLeft).hom ∧ Function.Injective (F.map insertRight).hom :=
  ⟨underlyingInjective left_split, underlyingInjective right_split⟩

private abbrev chosen (X Y : AugmentedWeilAlgebra.{1} ℚ) : (X ⨿ Y) ≅ tensorProduct ℚ X Y :=
  colimit.isoColimitCocone ⟨tensorProductCofan X Y, tensorProductIsBinaryCoproduct X Y⟩

private def tensorBimap {X Y X' Y' : AugmentedWeilAlgebra.{1} ℚ} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorProduct ℚ X Y ⟶ tensorProduct ℚ X' Y' :=
  (chosen X Y).inv ≫ coprod.map f g ≫ (chosen X' Y').hom

private theorem tensorBimap_desc {X Y X' Y' : AugmentedWeilAlgebra.{1} ℚ}
    (f : X ⟶ X') (g : Y ⟶ Y') : tensorBimap f g = tensorProductDesc
      (f ≫ tensorProductIncludeLeft ℚ X' Y') (g ≫ tensorProductIncludeRight ℚ X' Y') := by
  apply tensorProduct_hom_ext
  · have h : tensorProductIncludeLeft ℚ X Y ≫ (chosen X Y).inv = coprod.inl :=
      colimit.isoColimitCocone_ι_inv
        ⟨tensorProductCofan X Y, tensorProductIsBinaryCoproduct X Y⟩ (Discrete.mk WalkingPair.left)
    have h' : coprod.inl ≫ (chosen X' Y').hom = tensorProductIncludeLeft ℚ X' Y' :=
      colimit.isoColimitCocone_ι_hom
        ⟨tensorProductCofan X' Y', tensorProductIsBinaryCoproduct X' Y'⟩
        (Discrete.mk WalkingPair.left)
    rw [tensorBimap, ← Category.assoc, h, coprod.inl_map_assoc, h',
      tensorProductIncludeLeft_comp_desc]
  · have h : tensorProductIncludeRight ℚ X Y ≫ (chosen X Y).inv = coprod.inr :=
      colimit.isoColimitCocone_ι_inv
        ⟨tensorProductCofan X Y, tensorProductIsBinaryCoproduct X Y⟩ (Discrete.mk WalkingPair.right)
    have h' : coprod.inr ≫ (chosen X' Y').hom = tensorProductIncludeRight ℚ X' Y' :=
      colimit.isoColimitCocone_ι_hom
        ⟨tensorProductCofan X' Y', tensorProductIsBinaryCoproduct X' Y'⟩
        (Discrete.mk WalkingPair.right)
    rw [tensorBimap, ← Category.assoc, h, coprod.inr_map_assoc, h',
      tensorProductIncludeRight_comp_desc]

private theorem tensorBimap_tmul {X Y X' Y' : AugmentedWeilAlgebra.{1} ℚ}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (F.map (tensorBimap f g)).hom (x ⊗ₜ[ℚ] y) =
      ((F.map f).hom x : X'.carrier) ⊗ₜ[ℚ] ((F.map g).hom y : Y'.carrier) := by
  rw [tensorBimap_desc, tensorProductDesc_tmul]
  let a : X'.carrier := (F.map f).hom x
  let b : Y'.carrier := (F.map g).hom y
  change ((a ⊗ₜ[ℚ] (1 : Y'.carrier)) * ((1 : X'.carrier) ⊗ₜ[ℚ] b) :
    X'.carrier ⊗[ℚ] Y'.carrier) = a ⊗ₜ[ℚ] b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private abbrev bimap := tensorBimap insertLeft insertRight
private abbrev retraction := tensorBimap retractLeft retractRight

example : coprod.map insertLeft insertRight ≫ coprod.map retractLeft retractRight = 𝟙 (A ⨿ A) := by
  apply coprod.hom_ext
  · calc
      _ = insertLeft ≫ retractLeft ≫ coprod.inl := by
        rw [coprod.inl_map_assoc, coprod.inl_map]
      _ = _ := by rw [← Category.assoc, left_split, Category.id_comp, Category.comp_id]
  · calc
      _ = insertRight ≫ retractRight ≫ coprod.inr := by
        rw [coprod.inr_map_assoc, coprod.inr_map]
      _ = _ := by rw [← Category.assoc, right_split, Category.id_comp, Category.comp_id]

private def entry {n : ℕ} (v : Fin n → ℚ) : (Q n).carrier :=
  ULift.up (TrivSqZeroExt.inr v)

private def tangent {n : ℕ} (i : Fin n) : (Q n).carrier →ₗ[ℚ] ℚ :=
  (LinearMap.proj i).comp ((TrivSqZeroExt.sndHom ℚ (Fin n → ℚ)).comp
    ULift.moduleEquiv.toLinearMap)

private theorem tangent_map {m n : ℕ} (L : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (i : Fin n)
    (z : (Q m).carrier) : tangent i ((F.map (finiteSquareZeroMap ℚ L)).hom z) = L z.down.snd i := by
  change ((F.map (finiteSquareZeroMap ℚ L)).hom z).down.snd i = _
  rw [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]

private def mixed {m n : ℕ} (i : Fin m) (j : Fin n) : (Q m).carrier ⊗[ℚ] (Q n).carrier →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp (_root_.TensorProduct.map (tangent i) (tangent j))

private theorem mixed_tmul {m n : ℕ} (i : Fin m) (j : Fin n)
    (x : (Q m).carrier) (y : (Q n).carrier) :
    mixed i j (x ⊗ₜ[ℚ] y) = tangent i x * tangent j y := by
  simp only [mixed, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, smul_eq_mul]

private theorem mixed_bimap {p q r s : ℕ} (L : (Fin p → ℚ) →ₗ[ℚ] (Fin r → ℚ))
    (M : (Fin q → ℚ) →ₗ[ℚ] (Fin s → ℚ)) (i : Fin r) (j : Fin s)
    (x : (Q p).carrier) (y : (Q q).carrier) :
    mixed i j ((F.map (tensorBimap (finiteSquareZeroMap ℚ L) (finiteSquareZeroMap ℚ M))).hom
      (x ⊗ₜ[ℚ] y)) = L x.down.snd i * M y.down.snd j := by
  let f : Q p ⟶ Q r := finiteSquareZeroMap ℚ L
  let g : Q q ⟶ Q s := finiteSquareZeroMap ℚ M
  let fx : (Q r).carrier := (F.map f).hom x
  let gy : (Q s).carrier := (F.map g).hom y
  calc
    _ = mixed i j (fx ⊗ₜ[ℚ] gy) := congrArg (mixed i j) (tensorBimap_tmul f g x y)
    _ = tangent i fx * tangent j gy := mixed_tmul i j fx gy
    _ = _ := congrArg₂ (· * ·) (tangent_map L i x) (tangent_map M j y)

private def source : (tensorProduct ℚ A A).carrier := entry ![3] ⊗ₜ[ℚ] entry ![5]
private def separate : (tensorProduct ℚ B C).carrier := entry ![7, 11] ⊗ₜ[ℚ] entry ![13, 17, 19]

example : mixed (1 : Fin 2) (1 : Fin 3) ((F.map bimap).hom source) = 30 := by
  refine (mixed_bimap leftDirections rightDirections 1 1 (entry ![3]) (entry ![5])).trans ?_
  change ((2 : ℚ) * 3) * (1 * 5) = 30
  norm_num

example : mixed (0 : Fin 2) (2 : Fin 3) ((F.map bimap).hom source) = -15 := by
  refine (mixed_bimap leftDirections rightDirections 0 2 (entry ![3]) (entry ![5])).trans ?_
  change ((1 : ℚ) * 3) * (-1 * 5) = -15
  norm_num

/-- On an independently given tensor the original mixed detector reads the selected coordinates. -/
example : TensorProduct.detectMixed ((F.map retraction).hom separate) = 119 := by
  change mixed (0 : Fin 1) (0 : Fin 1) ((F.map retraction).hom separate) = _
  refine (mixed_bimap readLeft readRight 0 0 (entry ![7, 11]) (entry ![13, 17, 19])).trans ?_
  change (7 : ℚ) * 17 = 119
  norm_num

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorBimapSplitInjective
