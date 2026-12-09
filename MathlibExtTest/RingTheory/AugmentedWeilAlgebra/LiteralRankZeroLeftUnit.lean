/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
import Mathlib.Algebra.Field.Rat
meta import Mathlib.Tactic.NormNum

/-! A literal rank-zero left factor retains its scalar action on a tangent, even though its
stored order differs from that of the scalar coefficient algebra. -/

noncomputable section

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct

namespace LiteralRankZeroLeftUnitTests

private abbrev A := finiteSquareZero.{1} ℚ 0
private abbrev W := finiteSquareZero.{1} ℚ 1
private abbrev S := trivialScalar.{1} ℚ
private abbrev F := forgetToCommAlgCat.{1, 0} (𝕜 := ℚ)
private abbrev zeroIso := finiteSquareZeroZeroIso.{1} ℚ
private abbrev unitor := tensorProductLeftUnit ℚ W
private abbrev scalarOut : A.carrier →ₐ[ℚ] S.carrier := (F.map zeroIso.hom).hom
private abbrev scalarIn : S.carrier →ₐ[ℚ] A.carrier := (F.map zeroIso.inv).hom

example : A.order = 1 ∧ S.order = 0 ∧ (tensorProduct ℚ A W).order = 2 ∧
    (tensorProduct ℚ S W).order = 1 := ⟨rfl, rfl, rfl, rfl⟩

example : RingHom.ker A.augmentation = ⊥ := by
  apply (RingHom.injective_iff_ker_eq_bot _).mp
  exact ((finiteSquareZeroZeroAlgEquiv.{1} ℚ).trans ULift.algEquiv).injective

private def coefficient (q : ℚ) : A.carrier := ULift.up ⟨q, 0⟩
private def entry (a b : ℚ) : W.carrier := ULift.up ⟨a, fun _ ↦ b⟩
private def leftInput : A.carrier := coefficient (-3)
private def rightInput : W.carrier := entry 0 5
private def inverseInput : W.carrier := entry 7 (-11)

private def input : A.carrier ⊗[ℚ] W.carrier :=
  let left : A.carrier →ₐ[ℚ] A.carrier ⊗[ℚ] W.carrier :=
    (F.map (tensorProductIncludeLeft ℚ A W)).hom
  let right : W.carrier →ₐ[ℚ] A.carrier ⊗[ℚ] W.carrier :=
    (F.map (tensorProductIncludeRight ℚ A W)).hom
  left leftInput * right rightInput

private theorem input_tmul : input = leftInput ⊗ₜ[ℚ] rightInput := by
  change (leftInput ⊗ₜ[ℚ] (1 : W.carrier)) * ((1 : A.carrier) ⊗ₜ[ℚ] rightInput) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def normalizeLeft : A.carrier ⊗[ℚ] W.carrier →ₐ[ℚ] S.carrier ⊗[ℚ] W.carrier :=
  Algebra.TensorProduct.map scalarOut (AlgHom.id ℚ W.carrier)

private def restoreLeft : S.carrier ⊗[ℚ] W.carrier →ₐ[ℚ] A.carrier ⊗[ℚ] W.carrier :=
  Algebra.TensorProduct.map scalarIn (AlgHom.id ℚ W.carrier)

private def coefficientLeg : A ⟶ W := zeroIso.hom ≫ fromScalarCoefficient ℚ W

example : ((F.map unitor.hom).hom (normalizeLeft input)).down.snd 0 = (-15 : ℚ) := by
  rw [input_tmul]
  have h : normalizeLeft (leftInput ⊗ₜ[ℚ] rightInput) =
      (ULift.up (-3) : S.carrier) ⊗ₜ[ℚ] rightInput :=
    Algebra.TensorProduct.map_tmul scalarOut (AlgHom.id ℚ W.carrier) _ _
  have hu := tensorProductLeftUnit_hom_tmul ℚ W (ULift.up (-3) : S.carrier) rightInput
  calc
    _ = (((F.map unitor.hom).hom ((ULift.up (-3) : S.carrier) ⊗ₜ[ℚ] rightInput))).down.snd 0 :=
      congrArg (fun t : S.carrier ⊗[ℚ] W.carrier ↦ ((F.map unitor.hom).hom t).down.snd 0) h
    _ = (((-3 : ℚ) • rightInput) : W.carrier).down.snd 0 :=
      congrArg (fun a : W.carrier ↦ a.down.snd 0) hu
    _ = -15 := by
      change (-3 : ℚ) * 5 = -15
      norm_num

example : ((F.map (tensorProductDesc coefficientLeg (𝟙 W))).hom input).down.snd 0 =
    (-15 : ℚ) := by
  rw [input_tmul, tensorProductDesc_tmul]
  change ((-3 : ℚ) * 5 + 0 * 0) = -15
  norm_num

-- Read the inverse on a separately supplied input, on the literal rank-zero carrier.
example : restoreLeft ((F.map unitor.inv).hom inverseInput) =
    coefficient 1 ⊗ₜ[ℚ] entry 7 (-11) := by
  have h : ((F.map unitor.inv).hom inverseInput : S.carrier ⊗[ℚ] W.carrier) =
      (ULift.up 1 : S.carrier) ⊗ₜ[ℚ] inverseInput := tensorProductLeftUnit_inv_apply ℚ W _
  calc
    _ = restoreLeft ((ULift.up 1 : S.carrier) ⊗ₜ[ℚ] inverseInput) := congrArg restoreLeft h
    _ = _ := Algebra.TensorProduct.map_tmul scalarIn (AlgHom.id ℚ W.carrier) _ _

end LiteralRankZeroLeftUnitTests
