/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
meta import Mathlib.Tactic.NormNum

/-! Into the iterated dual numbers, dropping a left tangent kills its mixed word but
retains the mixed word of the other left tangent with the same right tangent. -/

noncomputable section

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct Pointwise

namespace TensorDescSelectiveMixedTests

private abbrev D := DualNumber ℚ
private abbrev DD := DualNumber D
private abbrev aug : DD →ₐ[ℚ] ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (TrivSqZeroExt.fstHom ℚ D D)

private theorem cube : RingHom.ker aug ^ 3 = ⊥ := by
  let I : Ideal DD := RingHom.ker aug
  change I ^ 3 = ⊥
  apply le_antisymm ?_ bot_le
  rw [show (3 : ℕ) = 2 + 1 from rfl, Submodule.pow_succ,
    Submodule.pow_succ (n := 1), Submodule.pow_one]
  apply Ideal.mul_le.mpr
  intro ab hab c hc
  apply Ideal.mem_bot.mpr
  refine Submodule.mul_induction_on hab ?_ ?_
  · intro a ha b hb
    have ha' : a.fst.fst = 0 := RingHom.mem_ker.mp ha
    have hb' : b.fst.fst = 0 := RingHom.mem_ker.mp hb
    have hc' : c.fst.fst = 0 := RingHom.mem_ker.mp hc
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, ha', hb', hc', mul_zero, zero_mul, add_zero, zero_add,
        TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
  · intro x y hx hy
    rw [add_mul, hx, hy, add_zero]

private def target : AugmentedWeilAlgebra.{0} ℚ where
  carrier := CommAlgCat.of ℚ DD
  augmentation := aug
  moduleFinite := by
    let : Module.Finite ℚ D := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
    exact inferInstanceAs (Module.Finite ℚ (D × D))
  order := 2
  augmentationKernel_pow_succ := cube

private abbrev A := finiteSquareZero.{0} ℚ 2
private abbrev B := finiteSquareZero.{0} ℚ 1
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private abbrev source := tensorProduct ℚ A B
private abbrev dual := finiteSquareZeroOneAlgEquivDualNumber.{0} ℚ
private abbrev inner := TrivSqZeroExt.inlAlgHom ℚ D D
private abbrev outer : D →ₐ[ℚ] DD :=
  DualNumber.lift ⟨(Algebra.ofId ℚ DD, (DualNumber.eps : DD)),
    DualNumber.eps_mul_eps, fun a ↦ by
      change (DualNumber.eps : DD) * algebraMap ℚ DD a = algebraMap ℚ DD a * DualNumber.eps
      exact mul_comm (DualNumber.eps : DD) (algebraMap ℚ DD a)⟩

private theorem outer_eval (z : D) :
    outer z = algebraMap ℚ DD z.fst + algebraMap ℚ DD z.snd * DualNumber.eps := rfl

private theorem outerAug (z : D) : aug (outer z) = z.fst := by
  rw [outer_eval, map_add, map_mul, aug.commutes, aug.commutes]
  change z.fst + z.snd * 0 = z.fst
  rw [mul_zero, add_zero]

private def leftDirections : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ (-2 : ℚ) • LinearMap.proj 1
private def rightDirections : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) := (3 : ℚ) • LinearMap.id

private abbrev rankOne {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) :
    (finiteSquareZero.{0} ℚ n).carrier →ₐ[ℚ] D :=
  dual.toAlgHom.comp (F.map (finiteSquareZeroMap ℚ L)).hom

private theorem rankOne_fst {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))
    (z : (finiteSquareZero.{0} ℚ n).carrier) : (rankOne L z).fst = z.down.fst := by
  let w : B.carrier := (F.map (finiteSquareZeroMap ℚ L)).hom z
  exact (finiteSquareZeroOneAlgEquivDualNumber_augmentation ℚ w).trans
    (TrivSqZeroExt.fst_map L z.down)

private theorem rankOne_snd {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))
    (z : (finiteSquareZero.{0} ℚ n).carrier) : (rankOne L z).snd = L z.down.snd 0 := by
  let w : B.carrier := (F.map (finiteSquareZeroMap ℚ L)).hom z
  exact (finiteSquareZeroOneAlgEquivDualNumber_snd ℚ w).trans
    (congrArg (fun t : Fin 1 → ℚ ↦ t 0) (TrivSqZeroExt.snd_map L z.down))

private def f : A ⟶ target := homMk (inner.comp (rankOne leftDirections))
  (AlgHom.ext fun z ↦ rankOne_fst leftDirections z)
private def g : B ⟶ target := homMk (outer.comp (rankOne rightDirections))
  (AlgHom.ext fun z ↦ (outerAug _).trans (rankOne_fst rightDirections z))
private abbrev desc : source ⟶ target := tensorProductDesc f g

private def dropped : A.carrier := ULift.up (0, ![5, 0])
private def kept : A.carrier := ULift.up (0, ![0, -7])
private def right : B.carrier := ULift.up (0, ![-3])

private def word (x : A.carrier) : source.carrier :=
  (F.map (tensorProductIncludeLeft ℚ A B)).hom x *
    (F.map (tensorProductIncludeRight ℚ A B)).hom right

private theorem word_tmul (x : A.carrier) : word x = x ⊗ₜ[ℚ] right := by
  change (x ⊗ₜ[ℚ] (1 : B.carrier)) * ((1 : A.carrier) ⊗ₜ[ℚ] right) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def tangent {n : ℕ} (i : Fin n) : (finiteSquareZero.{0} ℚ n).carrier →ₗ[ℚ] ℚ :=
  (LinearMap.proj i).comp ((TrivSqZeroExt.sndHom ℚ (Fin n → ℚ)).comp ULift.moduleEquiv.toLinearMap)

private def mixed (i : Fin 2) : A.carrier ⊗[ℚ] B.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map (tangent i) (tangent 0))

private theorem sourceRead (i : Fin 2) (z : A.carrier) :
    mixed i (word z) = z.down.snd i * (-3 : ℚ) := by
  rw [word_tmul]
  simp only [mixed, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, smul_eq_mul]
  rfl

example : word dropped ≠ 0 ∧ word kept ≠ 0 := by
  have hd : mixed 0 (word dropped) = -15 := by
    rw [sourceRead]
    change (5 : ℚ) * (-3) = -15
    norm_num
  have hk : mixed 1 (word kept) = 21 := by
    rw [sourceRead]
    change (-7 : ℚ) * (-3) = 21
    norm_num
  constructor
  · intro h
    have hz := hd.symm.trans ((congrArg (mixed 0) h).trans (map_zero _))
    norm_num at hz
  · intro h
    have hz := hk.symm.trans ((congrArg (mixed 1) h).trans (map_zero _))
    norm_num at hz

private theorem innerValue (z : A.carrier) (hz : z.down.fst = 0) :
    (F.map f).hom z = TrivSqZeroExt.inl (0, leftDirections z.down.snd 0) := by
  change inner (rankOne leftDirections z) = _
  have h : rankOne leftDirections z = (0, leftDirections z.down.snd 0) :=
    TrivSqZeroExt.ext ((rankOne_fst _ _).trans hz) (rankOne_snd _ _)
  exact congrArg inner h

private theorem rightValue : (F.map g).hom right = (⟨0, ⟨-9, 0⟩⟩ : DD) := by
  change outer (rankOne rightDirections right) = _
  have h : rankOne rightDirections right = (⟨0, -9⟩ : D) := by
    apply TrivSqZeroExt.ext
    · exact rankOne_fst _ _
    · rw [rankOne_snd]
      change (3 : ℚ) * (-3) = -9
      norm_num
  apply (congrArg outer h).trans
  refine (outer_eval (⟨0, -9⟩ : D)).trans ?_
  change algebraMap ℚ DD 0 + algebraMap ℚ DD (-9) * DualNumber.eps = _
  rw [map_zero, zero_add]
  change (TrivSqZeroExt.inl (⟨-9, 0⟩ : D) : DD) * TrivSqZeroExt.inr (1 : D) = _
  let scalar : D := ⟨-9, 0⟩
  calc
    _ = (TrivSqZeroExt.inr (scalar * (1 : D)) : DD) :=
      TrivSqZeroExt.inl_mul_inr (R := D) (M := D) scalar 1
    _ = _ := congrArg (fun t : D ↦ (TrivSqZeroExt.inr t : DD)) (mul_one scalar)

private def coords (z : DD) : ℚ × ℚ × ℚ × ℚ :=
  (z.fst.fst, z.fst.snd, z.snd.fst, z.snd.snd)

private theorem coords_word (a b : ℚ) :
    coords ((TrivSqZeroExt.inl (⟨0, a⟩ : D) : DD) * TrivSqZeroExt.inr (⟨b, 0⟩ : D)) =
      (0, 0, 0, a * b) := by
  let left : D := ⟨0, a⟩
  let right : D := ⟨b, 0⟩
  calc
    _ = coords (TrivSqZeroExt.inr (left * right)) :=
      congrArg coords (TrivSqZeroExt.inl_mul_inr (R := D) (M := D) left right)
    _ = _ := by
      change ((0 : ℚ), 0, 0 * b, 0 * 0 + a * b) = _
      rw [zero_mul, zero_mul, zero_add]

example : coords ((F.map desc).hom (word dropped)) = (0, 0, 0, 0) := by
  rw [word_tmul, tensorProductDesc_tmul]
  have h := innerValue dropped rfl
  change coords ((F.map f).hom dropped * (F.map g).hom right) = _
  rw [h, rightValue]
  exact (coords_word ((-2 : ℚ) * 0) (-9)).trans (by norm_num)

example : coords ((F.map desc).hom (word kept)) = (0, 0, 0, -126) := by
  rw [word_tmul, tensorProductDesc_tmul]
  have h := innerValue kept rfl
  change coords ((F.map f).hom kept * (F.map g).hom right) = _
  rw [h, rightValue]
  exact (coords_word ((-2 : ℚ) * (-7)) (-9)).trans (by norm_num)

end TensorDescSelectiveMixedTests
