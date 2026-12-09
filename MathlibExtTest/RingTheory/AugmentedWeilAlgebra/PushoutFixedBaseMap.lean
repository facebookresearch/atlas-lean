/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Pushout
import all MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver
meta import Mathlib.Tactic.NormNum

/-! A factor endomorphism fixes the common dual-number action but scales a direction
outside that action. A mixed coefficient detects the change in both pushout presentations. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace PushoutFixedBaseMapTests

open MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver
  (A B C F f g fa ga direction P U q compare evalQuotient forwardTensor)

local instance : Algebra A.carrier B.carrier := fa.toRingHom.toAlgebra
local instance : Algebra A.carrier C.carrier := ga.toRingHom.toAlgebra
local instance : Algebra A.carrier ℚ := A.augmentation.toRingHom.toAlgebra
local instance : IsScalarTower ℚ A.carrier B.carrier := IsScalarTower.of_algHom fa
local instance : IsScalarTower ℚ A.carrier C.carrier := IsScalarTower.of_algHom ga

private def scaleLeft : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi ![LinearMap.proj 0, (-2 : ℚ) • LinearMap.proj 1]

private abbrev changeLeft : B ⟶ B := finiteSquareZeroMap ℚ scaleLeft
private abbrev leftAlg : B.carrier →ₐ[ℚ] B.carrier := (F.map changeLeft).hom

private theorem fixesBase : f ≫ changeLeft = f := by
  rw [← finiteSquareZeroMap_comp]
  congr 1
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i
  · rfl
  · change (-2 : ℚ) * 0 = 0
    exact mul_zero _

private abbrev inl := pushoutWeilInl f g
private abbrev inr := pushoutWeilInr f g

private theorem spanCondition : f ≫ (changeLeft ≫ inl) = g ≫ inr := by
  rw [← Category.assoc, fixesBase]
  exact (pushoutWeilCocone f g).condition

private def pushoutMap : P ⟶ P :=
  (pushoutWeilIsColimit f g).desc (PushoutCocone.mk (changeLeft ≫ inl) inr spanCondition)

private def relativeLeft : B.carrier →ₐ[A.carrier] B.carrier :=
  { leftAlg.toRingHom with
    commutes' := fun a ↦ congrArg (fun h : A ⟶ B ↦ (F.map h).hom a) fixesBase }

private def relativeMap : U →ₐ[A.carrier] U :=
  Algebra.TensorProduct.map relativeLeft (AlgHom.id A.carrier C.carrier)

private theorem evalPushout (x : B.carrier) (y : C.carrier) :
    (F.map pushoutMap).hom (q (x ⊗ₜ[ℚ] y)) = q (leftAlg x ⊗ₜ[ℚ] y) := by
  let l : B.carrier →ₐ[ℚ] P.carrier := (F.map (changeLeft ≫ inl)).hom
  let r : C.carrier →ₐ[ℚ] P.carrier := (F.map inr).hom
  have h : l.comp fa = r.comp ga := congrArg (fun m : A ⟶ P ↦ (F.map m).hom) spanCondition
  change quotientMediator f g l r h (q (x ⊗ₜ[ℚ] y)) = _
  refine (evalQuotient l r h _).trans ?_
  refine (Algebra.TensorProduct.lift_tmul l r (fun _ _ ↦ Commute.all _ _) x y).trans ?_
  let leftTensor := leftAlg x ⊗ₜ[ℚ] (1 : C.carrier)
  let rightTensor := (1 : B.carrier) ⊗ₜ[ℚ] y
  change q leftTensor * q rightTensor = _
  refine (map_mul q leftTensor rightTensor).symm.trans (congrArg q ?_)
  change (leftAlg x ⊗ₜ[ℚ] (1 : C.carrier)) * ((1 : B.carrier) ⊗ₜ[ℚ] y) =
    leftAlg x ⊗ₜ[ℚ] y
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

-- These directions are independent of the image of the common scalar algebra.
private def leftCoeff : B.carrier →ₗ[A.carrier] ℚ where
  toFun x := x.down.snd 1
  map_add' _ _ := rfl
  map_smul' a x := by
    change ((fa a).down * x.down).snd 1 = A.augmentation a * x.down.snd 1
    have h₀ : (fa a).down.fst = A.augmentation a := TrivSqZeroExt.fst_map _ _
    have h₁ : (fa a).down.snd 1 = 0 := by
      change (TrivSqZeroExt.map (direction 2 0) a.down).snd 1 = 0
      rw [TrivSqZeroExt.snd_map]
      rfl
    simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, h₀, h₁, mul_zero, add_zero]

private def rightCoeff : C.carrier →ₗ[A.carrier] ℚ where
  toFun y := y.down.snd 0
  map_add' _ _ := rfl
  map_smul' a y := by
    change ((ga a).down * y.down).snd 0 = A.augmentation a * y.down.snd 0
    have h₀ : (ga a).down.fst = A.augmentation a := TrivSqZeroExt.fst_map _ _
    have h₁ : (ga a).down.snd 0 = 0 := by
      change (TrivSqZeroExt.map (direction 3 1) a.down).snd 0 = 0
      rw [TrivSqZeroExt.snd_map]
      rfl
    simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, h₀, h₁, mul_zero, add_zero]

private def mixed : U →ₗ[A.carrier] ℚ :=
  (Algebra.TensorProduct.lift (AlgHom.id A.carrier ℚ) (AlgHom.id A.carrier ℚ)
    (fun _ _ ↦ Commute.all _ _)).toLinearMap.comp (TensorProduct.map leftCoeff rightCoeff)

private theorem mixed_tmul (x : B.carrier) (y : C.carrier) :
    mixed (x ⊗ₜ[A.carrier] y) = x.down.snd 1 * y.down.snd 0 := by
  simp only [mixed, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
  rfl

private def x : B.carrier := ULift.up (0, ![0, 4])
private def y : C.carrier := ULift.up (0, ![5, 0, 0])

private theorem inputCoeff : mixed (x ⊗ₜ[A.carrier] y) = 20 := by
  rw [mixed_tmul]
  change (4 : ℚ) * 5 = 20
  norm_num

example : (x ⊗ₜ[A.carrier] y : U) ≠ 0 := by
  intro h
  have hc : (20 : ℚ) = 0 := inputCoeff.symm.trans ((congrArg mixed h).trans (map_zero _))
  norm_num at hc

private theorem changedCoeff : mixed (leftAlg x ⊗ₜ[A.carrier] y) = -40 := by
  refine (mixed_tmul (leftAlg x) y).trans ?_
  have h : (leftAlg x).down.snd 1 = (-2 : ℚ) * 4 := by
    calc
      _ = (TrivSqZeroExt.map scaleLeft x.down).snd 1 :=
        congrArg (fun z : TrivSqZeroExt ℚ (Fin 2 → ℚ) ↦ z.snd 1)
          (finiteSquareZeroMap_apply ℚ scaleLeft x)
      _ = _ := by rw [TrivSqZeroExt.snd_map]; rfl
  have hy : y.down.snd 0 = (5 : ℚ) := rfl
  exact (congrArg₂ (· * ·) h hy).trans (by norm_num)

example : mixed (compare ((F.map pushoutMap).hom (q (x ⊗ₜ[ℚ] y)))) = -40 :=
  (congrArg (fun z : P.carrier ↦ mixed (compare z)) (evalPushout x y)).trans
    ((congrArg mixed (forwardTensor (leftAlg x) y)).trans changedCoeff)

example : mixed (relativeMap (compare (q (x ⊗ₜ[ℚ] y)))) = -40 :=
  (congrArg (fun z : U ↦ mixed (relativeMap z)) (forwardTensor x y)).trans
    ((congrArg mixed (Algebra.TensorProduct.map_tmul relativeLeft
      (AlgHom.id A.carrier C.carrier) x y)).trans changedCoeff)

end PushoutFixedBaseMapTests
