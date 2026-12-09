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

/-! Two target endomorphisms fix the common direction and scale different free
coordinates. Both routes are evaluated on a pure tensor with nonzero scalar and
infinitesimal parts; omitting either scaling changes the independent readback. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace WeilPushoutTwoTargetsTest

open MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver
  (A B C F f g fa ga direction T P U q compare left right relativeRead coords
    evalQuotient forwardTensor read_value coords_mul relativeReadRight x y)

local instance : Algebra A.carrier B.carrier := fa.toRingHom.toAlgebra
local instance : Algebra A.carrier C.carrier := ga.toRingHom.toAlgebra
local instance : IsScalarTower ℚ A.carrier B.carrier := IsScalarTower.of_algHom fa
local instance : IsScalarTower ℚ A.carrier C.carrier := IsScalarTower.of_algHom ga

private def bLinear (m : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun j ↦ if j = 0 then LinearMap.proj 0 else m • LinearMap.proj 1

private def cLinear (n : ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi fun j ↦ if j = 0 then n • LinearMap.proj 0 else LinearMap.proj j

private abbrev bMap (m : ℚ) : B ⟶ B := finiteSquareZeroMap ℚ (bLinear m)
private abbrev cMap (n : ℚ) : C ⟶ C := finiteSquareZeroMap ℚ (cLinear n)
private abbrev bAlg (m : ℚ) : B.carrier →ₐ[ℚ] B.carrier := (F.map (bMap m)).hom
private abbrev cAlg (n : ℚ) : C.carrier →ₐ[ℚ] C.carrier := (F.map (cMap n)).hom

private theorem bFix (m : ℚ) : f ≫ bMap m = f := by
  rw [← finiteSquareZeroMap_comp]
  congr 1
  ext a i
  fin_cases i <;> simp [direction, bLinear, LinearMap.comp_apply]

private theorem cFix (n : ℚ) : g ≫ cMap n = g := by
  rw [← finiteSquareZeroMap_comp]
  congr 1
  ext a i
  fin_cases i <;> simp [direction, cLinear, LinearMap.comp_apply]

private def cocone (m n : ℚ) : PushoutCocone f g :=
  PushoutCocone.mk (bMap m ≫ pushoutWeilInl f g) (cMap n ≫ pushoutWeilInr f g) (by
    rw [← Category.assoc, ← Category.assoc, bFix, cFix]
    exact (pushoutWeilCocone f g).condition)

private abbrev quotientRoute (m n : ℚ) : P.carrier →ₐ[ℚ] P.carrier :=
  (F.map ((pushoutWeilIsColimit f g).desc (cocone m n))).hom

private def bOver (m : ℚ) : B.carrier →ₐ[A.carrier] B.carrier :=
  { (bAlg m).toRingHom with
    commutes' := fun a ↦ DFunLike.congr_fun
      (congrArg (fun h : A ⟶ B ↦ (F.map h).hom) (bFix m)) a }

private def cOver (n : ℚ) : C.carrier →ₐ[A.carrier] C.carrier :=
  { (cAlg n).toRingHom with
    commutes' := fun a ↦ DFunLike.congr_fun
      (congrArg (fun h : A ⟶ C ↦ (F.map h).hom) (cFix n)) a }

private abbrev tensorRoute (m n : ℚ) : U →ₐ[A.carrier] U :=
  Algebra.TensorProduct.map (bOver m) (cOver n)

private theorem quotient_on_input (m n : ℚ) :
    quotientRoute m n (q (x ⊗ₜ[ℚ] y)) = q (bAlg m x ⊗ₜ[ℚ] cAlg n y) := by
  let l : B.carrier →ₐ[ℚ] P.carrier := left.comp (bAlg m)
  let r : C.carrier →ₐ[ℚ] P.carrier := right.comp (cAlg n)
  have h : l.comp fa = r.comp ga :=
    congrArg (fun h : A ⟶ P ↦ (F.map h).hom) (cocone m n).condition
  change quotientMediator f g l r h (q (x ⊗ₜ[ℚ] y)) = _
  refine (evalQuotient l r h _).trans ?_
  refine (Algebra.TensorProduct.lift_tmul l r (fun _ _ ↦ Commute.all _ _) x y).trans ?_
  let s : T.carrier := bAlg m x ⊗ₜ[ℚ] (1 : C.carrier)
  let t : T.carrier := (1 : B.carrier) ⊗ₜ[ℚ] cAlg n y
  change q s * q t = _
  have hst : s * t = bAlg m x ⊗ₜ[ℚ] cAlg n y := by
    have he : ((bAlg m x ⊗ₜ[ℚ] (1 : C.carrier)) * ((1 : B.carrier) ⊗ₜ[ℚ] cAlg n y) :
        B.carrier ⊗[ℚ] C.carrier) = bAlg m x ⊗ₜ[ℚ] cAlg n y := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact he
  exact (map_mul q s t).symm.trans (congrArg q hst)

private theorem imageB (m : ℚ) : bAlg m x = ULift.up (2, ![3, m * 7]) := by
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ (bLinear m) x).trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext i
    fin_cases i <;> rfl

private theorem imageC (n : ℚ) : cAlg n y = ULift.up (4, ![n * 5, 11, 29]) := by
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ (cLinear n) y).trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext i
    fin_cases i <;> rfl

private theorem read_tensor (m n : ℚ) :
    coords (relativeRead (bAlg m x ⊗ₜ[A.carrier] cAlg n y)) =
      (8, 34, 2 * (n * 5) + 4 * (m * 7)) := by
  have h := Algebra.TensorProduct.lift_tmul (AlgHom.id A.carrier B.carrier) relativeReadRight
    (fun _ _ ↦ Commute.all _ _) (bAlg m x) (cAlg n y)
  refine (congrArg coords h).trans ?_
  change coords (bAlg m x * relativeReadRight (cAlg n y)) = _
  let leftImage : B.carrier := ULift.up (2, ![3, m * 7])
  let rightImage : B.carrier := ULift.up (4, ![11, n * 5])
  have hl : bAlg m x = leftImage := imageB m
  have hr : relativeReadRight (cAlg n y) = rightImage :=
    (read_value (cAlg n y)).trans (by rw [imageC]; rfl)
  refine (congrArg₂ (fun a b : B.carrier ↦ coords (a * b)) hl hr).trans
    ((coords_mul leftImage rightImage).trans ?_)
  change ((2 : ℚ) * 4, 2 * 11 + 4 * 3, 2 * (n * 5) + 4 * (m * 7)) = _
  norm_num

/-- Descending along both postcomposed legs gives the expected quotient-side read. -/
example : coords (relativeRead (compare (quotientRoute 2 3 (q (x ⊗ₜ[ℚ] y))))) =
    (8, 34, 86) := by
  rw [quotient_on_input, forwardTensor, read_tensor]
  norm_num

/-- The native relative tensor map gives the same read on the original representative. -/
example : coords (relativeRead (tensorRoute 2 3 (compare (q (x ⊗ₜ[ℚ] y))))) =
    (8, 34, 86) := by
  rw [forwardTensor, Algebra.TensorProduct.map_tmul]
  exact (read_tensor 2 3).trans (by norm_num)

/-- Leaving either free direction unscaled gives a different observed coefficient. -/
example : (coords (relativeRead (tensorRoute 1 3 (x ⊗ₜ[A.carrier] y)))).2.2 = 58 ∧
    (coords (relativeRead (tensorRoute 2 1 (x ⊗ₜ[A.carrier] y)))).2.2 = 66 := by
  have read (m n : ℚ) : coords (relativeRead (tensorRoute m n (x ⊗ₜ[A.carrier] y))) =
      (8, 34, 2 * (n * 5) + 4 * (m * 7)) := by
    rw [Algebra.TensorProduct.map_tmul]
    exact read_tensor m n
  rw [read, read]
  norm_num

end WeilPushoutTwoTargetsTest
