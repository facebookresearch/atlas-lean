/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.NormNum

/-! Two noncommuting shears on each factor act on a mixed tensor. The successive
coproduct maps and the coproduct map of the factor composites have separate readbacks. -/

noncomputable section

open CategoryTheory Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace TensorCoprodMapCompositionTests

private abbrev W := finiteSquareZero.{1} ℚ 2
private abbrev F : AugmentedWeilAlgebra.{1} ℚ ⥤ CommAlgCat.{1} ℚ := forgetToCommAlgCat
private abbrev P := tensorProduct ℚ W W
private abbrev V := Fin 2 → ℚ
private abbrev u : V →ₗ[ℚ] ℚ := LinearMap.proj 0
private abbrev v : V →ₗ[ℚ] ℚ := LinearMap.proj 1

private def leftFirst : V →ₗ[ℚ] V := LinearMap.pi ![u + v, v]
private def leftSecond : V →ₗ[ℚ] V := LinearMap.pi ![u, u + v]
private def rightFirst : V →ₗ[ℚ] V := LinearMap.pi ![u, v - (2 : ℚ) • u]
private def rightSecond : V →ₗ[ℚ] V := LinearMap.pi ![u + (3 : ℚ) • v, v]

private abbrev arrow (m : V →ₗ[ℚ] V) : W ⟶ W := finiteSquareZeroMap ℚ m
private abbrev act (f : W ⟶ W) : W.carrier →ₐ[ℚ] W.carrier := (F.map f).hom
private abbrev run (f : P ⟶ P) : (W.carrier ⊗[ℚ] W.carrier) →ₐ[ℚ] (W.carrier ⊗[ℚ] W.carrier) :=
  (F.map f).hom

private abbrev chosen : (W ⨿ W) ≅ P :=
  colimit.isoColimitCocone ⟨tensorProductCofan W W, tensorProductIsBinaryCoproduct W W⟩

private def bimap (left right : W ⟶ W) : P ⟶ P :=
  chosen.inv ≫ coprod.map left right ≫ chosen.hom

private theorem bimap_tmul (left right : W ⟶ W) (x y : W.carrier) :
    run (bimap left right) (x ⊗ₜ[ℚ] y) = act left x ⊗ₜ[ℚ] act right y := by
  have transport : bimap left right = tensorProductDesc
      (left ≫ tensorProductIncludeLeft ℚ W W) (right ≫ tensorProductIncludeRight ℚ W W) := by
    apply tensorProduct_hom_ext
    · have hinv : tensorProductIncludeLeft ℚ W W ≫ chosen.inv = coprod.inl :=
        colimit.isoColimitCocone_ι_inv
          ⟨tensorProductCofan W W, tensorProductIsBinaryCoproduct W W⟩
          (Discrete.mk WalkingPair.left)
      have hhom : coprod.inl ≫ chosen.hom = tensorProductIncludeLeft ℚ W W :=
        colimit.isoColimitCocone_ι_hom
          ⟨tensorProductCofan W W, tensorProductIsBinaryCoproduct W W⟩
          (Discrete.mk WalkingPair.left)
      rw [bimap, ← Category.assoc, hinv, coprod.inl_map_assoc, hhom,
        tensorProductIncludeLeft_comp_desc]
    · have hinv : tensorProductIncludeRight ℚ W W ≫ chosen.inv = coprod.inr :=
        colimit.isoColimitCocone_ι_inv
          ⟨tensorProductCofan W W, tensorProductIsBinaryCoproduct W W⟩
          (Discrete.mk WalkingPair.right)
      have hhom : coprod.inr ≫ chosen.hom = tensorProductIncludeRight ℚ W W :=
        colimit.isoColimitCocone_ι_hom
          ⟨tensorProductCofan W W, tensorProductIsBinaryCoproduct W W⟩
          (Discrete.mk WalkingPair.right)
      rw [bimap, ← Category.assoc, hinv, coprod.inr_map_assoc, hhom,
        tensorProductIncludeRight_comp_desc]
  rw [transport]
  let a : W.carrier := act left x
  let b : W.carrier := act right y
  change (F.map (tensorProductDesc (left ≫ tensorProductIncludeLeft ℚ W W)
    (right ≫ tensorProductIncludeRight ℚ W W))).hom (x ⊗ₜ[ℚ] y) = a ⊗ₜ[ℚ] b
  rw [tensorProductDesc_tmul]
  change ((a ⊗ₜ[ℚ] (1 : W.carrier)) * ((1 : W.carrier) ⊗ₜ[ℚ] b) : P.carrier) = a ⊗ₜ[ℚ] b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def tangent (i : Fin 2) : W.carrier →ₗ[ℚ] ℚ :=
  (LinearMap.proj i).comp ((TrivSqZeroExt.sndHom ℚ V).comp ULift.moduleEquiv.toLinearMap)

private def mixed (i j : Fin 2) : W.carrier ⊗[ℚ] W.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map (tangent i) (tangent j))

private theorem mixed_tmul (i j : Fin 2) (x y : W.carrier) :
    mixed i j (x ⊗ₜ[ℚ] y) = tangent i x * tangent j y := by
  simp only [mixed, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, smul_eq_mul]

private theorem tangent_step (m : V →ₗ[ℚ] V) (z : W.carrier) :
    ((F.map (arrow m)).hom z).down.snd = m z.down.snd := by
  rw [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]

private theorem tangent_twice (first second : V →ₗ[ℚ] V) (i : Fin 2) (z : W.carrier) :
    tangent i ((F.map (arrow first ≫ arrow second)).hom z) = second (first z.down.snd) i := by
  change (act (arrow second) (act (arrow first) z)).down.snd i = _
  exact congrArg (fun w : V ↦ w i)
    ((tangent_step second (act (arrow first) z)).trans
      (congrArg (fun w : V ↦ second w) (tangent_step first z)))

private def x : W.carrier := ULift.up (TrivSqZeroExt.inr ![2, 3])
private def y : W.carrier := ULift.up (TrivSqZeroExt.inr ![5, -1])
private abbrev input : P.carrier := x ⊗ₜ[ℚ] y

example : input ≠ 0 := by
  intro h
  have hc : (10 : ℚ) = 0 := by
    calc
      10 = mixed 0 0 input := by
        rw [mixed_tmul]
        change (10 : ℚ) = 2 * 5
        norm_num
      _ = 0 := (congrArg (mixed 0 0) h).trans (map_zero _)
  exact (by decide : (10 : ℚ) ≠ 0) hc

private abbrev firstRoute := bimap (arrow leftFirst) (arrow rightFirst)
private abbrev secondRoute := bimap (arrow leftSecond) (arrow rightSecond)

example : mixed 0 0 ((F.map (firstRoute ≫ secondRoute)).hom input) = -140 := by
  let a := act (arrow leftFirst) x
  let b := act (arrow rightFirst) y
  let c := act (arrow leftSecond) a
  let d := act (arrow rightSecond) b
  calc
    _ = mixed 0 0 (run secondRoute (a ⊗ₜ[ℚ] b)) :=
      congrArg (fun z ↦ mixed 0 0 (run secondRoute z)) (bimap_tmul _ _ x y)
    _ = mixed 0 0 (c ⊗ₜ[ℚ] d) := congrArg (mixed 0 0) (bimap_tmul _ _ a b)
    _ = tangent 0 c * tangent 0 d := mixed_tmul 0 0 c d
    _ = leftSecond (leftFirst x.down.snd) 0 * rightSecond (rightFirst y.down.snd) 0 :=
      congrArg₂ (· * ·) (tangent_twice leftFirst leftSecond 0 x)
        (tangent_twice rightFirst rightSecond 0 y)
    _ = -140 := by
      change ((2 + 3 : ℚ) * (5 + 3 * (-1 - 2 * 5))) = -140
      norm_num

private theorem singleRead (l₁ l₂ r₁ r₂ : V →ₗ[ℚ] V) :
    mixed 0 0 ((F.map (bimap (arrow l₁ ≫ arrow l₂) (arrow r₁ ≫ arrow r₂))).hom input) =
      l₂ (l₁ x.down.snd) 0 * r₂ (r₁ y.down.snd) 0 := by
  let a := act (arrow l₁ ≫ arrow l₂) x
  let b := act (arrow r₁ ≫ arrow r₂) y
  calc
    _ = mixed 0 0 (a ⊗ₜ[ℚ] b) := congrArg (mixed 0 0) (bimap_tmul _ _ x y)
    _ = tangent 0 a * tangent 0 b := mixed_tmul 0 0 a b
    _ = _ := congrArg₂ (· * ·) (tangent_twice l₁ l₂ 0 x) (tangent_twice r₁ r₂ 0 y)

example : mixed 0 0 ((F.map (bimap (arrow leftFirst ≫ arrow leftSecond)
    (arrow rightFirst ≫ arrow rightSecond))).hom input) = -140 := by
  rw [singleRead]
  change ((2 + 3 : ℚ) * (5 + 3 * (-1 - 2 * 5))) = -140
  norm_num

-- Reversing either pair separately changes the result.
example : mixed 0 0 ((F.map (bimap (arrow leftSecond ≫ arrow leftFirst)
    (arrow rightFirst ≫ arrow rightSecond))).hom input) = -196 := by
  rw [singleRead]
  change ((2 + (2 + 3) : ℚ) * (5 + 3 * (-1 - 2 * 5))) = -196
  norm_num

example : mixed 0 0 ((F.map (bimap (arrow leftFirst ≫ arrow leftSecond)
    (arrow rightSecond ≫ arrow rightFirst))).hom input) = 10 := by
  rw [singleRead]
  change ((2 + 3 : ℚ) * (5 + 3 * (-1))) = 10
  norm_num

end TensorCoprodMapCompositionTests
