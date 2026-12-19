/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import all MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
import Mathlib.Tactic.NormNum

/-! The tensor coproduct mediator of two augmentations erases the two tangent
contributions independently and retains the scalar contribution. -/

noncomputable section

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorTwoAugmentations

open MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct (QW tangentCoefficient)

private abbrev A := QW
private abbrev B : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ 2
private abbrev T := tensorProduct ℚ A B
private abbrev f := toScalarCoefficient ℚ A
private abbrev g := toScalarCoefficient ℚ B
private abbrev fAlg := (forgetToCommAlgCat.map f).hom
private abbrev gAlg := (forgetToCommAlgCat.map g).hom
private abbrev mediator := (forgetToCommAlgCat.map (tensorProductDesc f g)).hom

private def da (a t : ℚ) : A.carrier := ULift.up (a, fun _ ↦ t)
private def db (a t : ℚ) : B.carrier := ULift.up (a, fun i ↦ if i = 1 then t else 0)
private abbrev leftTangent := da 0 2
private abbrev rightTangent := db 0 4

-- The factor maps retain independently supplied scalar coordinates.
example : (fAlg (da 3 5)).down = 3 ∧ (gAlg (db 7 11)).down = 7 := ⟨rfl, rfl⟩

example : ¬ Function.Injective fAlg ∧ ¬ Function.Injective gAlg := by
  constructor
  · intro injective
    have h : leftTangent = 0 := injective (by rfl : fAlg leftTangent = fAlg 0)
    have bad := congrArg (fun a : A.carrier ↦ a.down.snd 0) h
    change (2 : ℚ) = 0 at bad
    norm_num at bad
  · intro injective
    have h : rightTangent = 0 := injective (by rfl : gAlg rightTangent = gAlg 0)
    have bad := congrArg (fun a : B.carrier ↦ a.down.snd 1) h
    change (4 : ℚ) = 0 at bad
    norm_num at bad

private abbrev leftPiece : T.carrier :=
  (forgetToCommAlgCat.map (tensorProductIncludeLeft ℚ A B)).hom leftTangent
private abbrev rightPiece : T.carrier :=
  (forgetToCommAlgCat.map (tensorProductIncludeRight ℚ A B)).hom rightTangent
private abbrev scalarPiece : T.carrier := da 3 0 ⊗ₜ[ℚ] db 7 0

private def rightCoordinate : B.carrier →ₗ[ℚ] ℚ :=
  (LinearMap.proj 1).comp ((TrivSqZeroExt.sndHom ℚ (Fin 2 → ℚ)).comp ULift.moduleEquiv.toLinearMap)

private def readPair (p : A.carrier →ₗ[ℚ] ℚ) (q : B.carrier →ₗ[ℚ] ℚ) : T.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map p q)

private theorem readPair_tmul (p : A.carrier →ₗ[ℚ] ℚ) (q : B.carrier →ₗ[ℚ] ℚ)
    (a : A.carrier) (b : B.carrier) : readPair p q (a ⊗ₜ[ℚ] b) = p a * q b := by
  change TensorProduct.lid ℚ ℚ (TensorProduct.map p q (a ⊗ₜ[ℚ] b)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul]

private abbrev readLeft := readPair tangentCoefficient B.augmentation.toLinearMap
private abbrev readRight := readPair A.augmentation.toLinearMap rightCoordinate

-- Both elements of the original tensor are nonzero, with different occupied coordinates.
example : (readLeft leftPiece, readRight leftPiece, readLeft rightPiece, readRight rightPiece) =
    (2, 0, 0, 4) := by
  change (readLeft (leftTangent ⊗ₜ[ℚ] (1 : B.carrier)),
    readRight (leftTangent ⊗ₜ[ℚ] (1 : B.carrier)),
    readLeft ((1 : A.carrier) ⊗ₜ[ℚ] rightTangent),
    readRight ((1 : A.carrier) ⊗ₜ[ℚ] rightTangent)) = _
  simp only [readLeft, readRight, readPair_tmul]
  change ((2 : ℚ) * 1, 0 * 0, 0 * 0, 1 * 4) = (2, 0, 0, 4)
  norm_num

private theorem mediator_tmul (a : A.carrier) (b : B.carrier) :
    (mediator (a ⊗ₜ[ℚ] b)).down = a.down.fst * b.down.fst := rfl

example : (mediator leftPiece).down = 0 ∧ (mediator rightPiece).down = 0 ∧
    (mediator scalarPiece).down = 21 := by
  change (mediator (leftTangent ⊗ₜ[ℚ] (1 : B.carrier))).down = 0 ∧
    (mediator ((1 : A.carrier) ⊗ₜ[ℚ] rightTangent)).down = 0 ∧
    (mediator (da 3 0 ⊗ₜ[ℚ] db 7 0)).down = 21
  simp only [mediator_tmul]
  change (0 : ℚ) * 1 = 0 ∧ (1 : ℚ) * 0 = 0 ∧ (3 : ℚ) * 7 = 21
  norm_num

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorTwoAugmentations
