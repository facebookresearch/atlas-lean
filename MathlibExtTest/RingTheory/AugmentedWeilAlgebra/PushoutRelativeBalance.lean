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

/-! A mixed balancing relation preserves a nonzero tangent coefficient in both presentations.
The two representatives are formed by the original scalar actions on different factors. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutRelativeBalance

open MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutTensorOver
  (A B C F f g fa ga direction T U q compare epsilon f_epsilon g_epsilon
    agree coords coords_mul evalQuotient forwardTensor inverseTensor quotientRead relativeRead
    relativeReadRight readAlg read_value)

local instance : Algebra A.carrier B.carrier := fa.toRingHom.toAlgebra
local instance : Algebra A.carrier C.carrier := ga.toRingHom.toAlgebra
local instance : IsScalarTower ℚ A.carrier B.carrier := IsScalarTower.of_algHom fa
local instance : IsScalarTower ℚ A.carrier C.carrier := IsScalarTower.of_algHom ga

private def pointB (s b₀ b₁ : ℚ) : B.carrier := ULift.up (s, ![b₀, b₁])
private def pointC (s c₀ c₁ c₂ : ℚ) : C.carrier := ULift.up (s, ![c₀, c₁, c₂])
private abbrev leftFactor : B.carrier := pointB 2 7 9
private abbrev rightFactor : C.carrier := pointC 5 11 13 17
private abbrev leftAction : B.carrier := epsilon • leftFactor
private abbrev rightAction : C.carrier := epsilon • rightFactor

private theorem leftAction_value : leftAction = pointB 0 2 0 := by
  change fa epsilon * leftFactor = _
  rw [f_epsilon]
  apply ULift.ext
  apply TrivSqZeroExt.ext
  · change (0 : ℚ) * 2 = 0
    norm_num
  · funext index
    fin_cases index
    · change (0 : ℚ) * 7 + 1 * 2 = 2
      norm_num
    · change (0 : ℚ) * 9 + 0 * 2 = 0
      norm_num

private theorem rightAction_value : rightAction = pointC 0 0 5 0 := by
  change ga epsilon * rightFactor = _
  rw [g_epsilon]
  apply ULift.ext
  apply TrivSqZeroExt.ext
  · change (0 : ℚ) * 5 = 0
    norm_num
  · funext index
    fin_cases index
    · change (0 : ℚ) * 11 + 0 * 5 = 0
      norm_num
    · change (0 : ℚ) * 13 + 1 * 5 = 5
      norm_num
    · change (0 : ℚ) * 17 + 0 * 5 = 0
      norm_num

example : (leftAction ⊗ₜ[A.carrier] rightFactor : U) = leftFactor ⊗ₜ[A.carrier] rightAction :=
  TensorProduct.smul_tmul epsilon leftFactor rightFactor

example : q (leftAction ⊗ₜ[ℚ] rightFactor) = q (leftFactor ⊗ₜ[ℚ] rightAction) := by
  let x : T.carrier := fa epsilon ⊗ₜ[ℚ] (1 : C.carrier)
  let y : T.carrier := (1 : B.carrier) ⊗ₜ[ℚ] ga epsilon
  let z : T.carrier := leftFactor ⊗ₜ[ℚ] rightFactor
  have relation : q x = q y :=
    DFunLike.congr_fun (congrArg (fun arrow ↦ (F.map arrow).hom)
      (pushoutWeilCocone f g).condition) epsilon
  have leftProduct : x * z = leftAction ⊗ₜ[ℚ] rightFactor := by
    change (fa epsilon ⊗ₜ[ℚ] (1 : C.carrier)) * (leftFactor ⊗ₜ[ℚ] rightFactor) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  have rightProduct : y * z = leftFactor ⊗ₜ[ℚ] rightAction := by
    change ((1 : B.carrier) ⊗ₜ[ℚ] ga epsilon) * (leftFactor ⊗ₜ[ℚ] rightFactor) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  rw [← leftProduct, ← rightProduct, map_mul, map_mul, relation]

private theorem readRelative (b : B.carrier) (c : C.carrier) :
    relativeRead (b ⊗ₜ[A.carrier] c) = b * readAlg c :=
  Algebra.TensorProduct.lift_tmul (AlgHom.id A.carrier B.carrier) relativeReadRight
    (fun _ _ ↦ Commute.all _ _) b c

private theorem readQuotient (b : B.carrier) (c : C.carrier) :
    quotientRead (q (b ⊗ₜ[ℚ] c)) = b * readAlg c :=
  (evalQuotient _ _ agree (b ⊗ₜ[ℚ] c)).trans
    (Algebra.TensorProduct.lift_tmul (AlgHom.id ℚ B.carrier) readAlg
      (fun _ _ ↦ Commute.all _ _) b c)

private theorem productRead (s b₀ b₁ t c₀ c₁ c₂ : ℚ) :
    coords (pointB s b₀ b₁ * readAlg (pointC t c₀ c₁ c₂)) =
      (s * t, s * c₁ + t * b₀, s * c₀ + t * b₁) := by
  have image : readAlg (pointC t c₀ c₁ c₂) = pointB t c₁ c₀ := read_value _
  rw [image]
  exact coords_mul _ _

-- Each comparison map is evaluated at two original mixed representatives.
example : coords (relativeRead (compare (q (leftAction ⊗ₜ[ℚ] rightFactor)))) = (0, 10, 0) := by
  rw [forwardTensor, readRelative, leftAction_value, productRead]
  norm_num

example : coords (relativeRead (compare (q (leftFactor ⊗ₜ[ℚ] rightAction)))) = (0, 10, 0) := by
  rw [forwardTensor, readRelative, rightAction_value, productRead]
  norm_num

example : coords (quotientRead (compare.symm (leftAction ⊗ₜ[A.carrier] rightFactor))) =
    (0, 10, 0) := by
  rw [inverseTensor, readQuotient, leftAction_value, productRead]
  norm_num

example : coords (quotientRead (compare.symm (leftFactor ⊗ₜ[A.carrier] rightAction))) =
    (0, 10, 0) := by
  rw [inverseTensor, readQuotient, rightAction_value, productRead]
  norm_num

-- The wrong right leg sends the common direction into the free coordinate instead.
private abbrev wrongRight : A ⟶ C := finiteSquareZeroMap ℚ (direction 3 0)
private abbrev wrongAlg : A.carrier →ₐ[ℚ] C.carrier := (F.map wrongRight).hom
private abbrev wrongAction : C.carrier := wrongAlg epsilon * rightFactor

private theorem wrongImage : wrongAlg epsilon = pointC 0 1 0 0 := by
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ (direction 3 0) epsilon).trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext index
    fin_cases index <;> rfl

private theorem wrongAction_value : wrongAction = pointC 0 5 0 0 := by
  change wrongAlg epsilon * rightFactor = _
  rw [wrongImage]
  apply ULift.ext
  apply TrivSqZeroExt.ext
  · change (0 : ℚ) * 5 = 0
    norm_num
  · funext index
    fin_cases index
    · change (0 : ℚ) * 11 + 1 * 5 = 5
      norm_num
    · change (0 : ℚ) * 13 + 0 * 5 = 0
      norm_num
    · change (0 : ℚ) * 17 + 0 * 5 = 0
      norm_num

example : coords (relativeRead (compare (q (leftFactor ⊗ₜ[ℚ] wrongAction)))) = (0, 0, 10) ∧
    coords (quotientRead (compare.symm (leftFactor ⊗ₜ[A.carrier] wrongAction))) = (0, 0, 10) := by
  constructor
  · rw [forwardTensor, readRelative, wrongAction_value, productRead]
    norm_num
  · rw [inverseTensor, readQuotient, wrongAction_value, productRead]
    norm_num

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutRelativeBalance
