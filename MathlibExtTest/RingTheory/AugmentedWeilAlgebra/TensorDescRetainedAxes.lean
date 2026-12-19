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
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-! The tensor mediator retains the two tangent directions on distinct target axes,
but kills their mixed tensor because the target has square-zero augmentation ideal. -/

noncomputable section

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct

namespace TensorDescRetainedAxesTests

open MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
  (QW QT epsilon mixedTensor_ne_zero)

private abbrev V := finiteSquareZero.{1} ℚ 2
private abbrev F := forgetToCommAlgCat.{1, 0} (𝕜 := ℚ)

private def leftAxis : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![2 * v 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' a v := by ext i; fin_cases i <;> simp [mul_left_comm]

private def rightAxis : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![0, 3 * v 0]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' a v := by ext i; fin_cases i <;> simp [mul_left_comm]

private abbrev f : QW ⟶ V := finiteSquareZeroMap ℚ leftAxis
private abbrev g : QW ⟶ V := finiteSquareZeroMap ℚ rightAxis
private abbrev desc : QT ⟶ V := tensorProductDesc f g

private def coordinates (v : V.carrier) : ℚ × ℚ := (v.down.snd 0, v.down.snd 1)

private abbrev leftAlg : QW.carrier →ₐ[ℚ] V.carrier := (F.map f).hom
private abbrev rightAlg : QW.carrier →ₐ[ℚ] V.carrier := (F.map g).hom

example : coordinates ((F.map desc).hom (epsilon ⊗ₜ[ℚ] (1 : QW.carrier))) = (2, 0) := by
  rw [tensorProductDesc_tmul]
  change coordinates (leftAlg epsilon * rightAlg 1) = (2, 0)
  rw [map_one, mul_one]
  change (((F.map f).hom epsilon).down.snd 0, ((F.map f).hom epsilon).down.snd 1) = (2, 0)
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  change ((2 * 1 : ℚ), (0 : ℚ)) = (2, 0)
  rw [mul_one]

example : coordinates ((F.map desc).hom ((1 : QW.carrier) ⊗ₜ[ℚ] epsilon)) = (0, 3) := by
  rw [tensorProductDesc_tmul]
  change coordinates (leftAlg 1 * rightAlg epsilon) = (0, 3)
  rw [map_one, one_mul]
  change (((F.map g).hom epsilon).down.snd 0, ((F.map g).hom epsilon).down.snd 1) = (0, 3)
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  change ((0 : ℚ), (3 * 1 : ℚ)) = (0, 3)
  rw [mul_one]

-- The same tensor is nonzero in the original coproduct.
example : (epsilon ⊗ₜ[ℚ] epsilon : QW.carrier ⊗[ℚ] QW.carrier) ≠ 0 :=
  mixedTensor_ne_zero

example : (F.map desc).hom (epsilon ⊗ₜ[ℚ] epsilon) = 0 := by
  rw [tensorProductDesc_tmul]
  apply ULift.ext
  change ((F.map f).hom epsilon).down * ((F.map g).hom epsilon).down = 0
  rw [finiteSquareZeroMap_apply, finiteSquareZeroMap_apply]
  have he : epsilon.down = (TrivSqZeroExt.inr (fun _ ↦ 1) :
      TrivSqZeroExt ℚ (Fin 1 → ℚ)) := rfl
  rw [he, TrivSqZeroExt.map_inr, TrivSqZeroExt.map_inr]
  exact TrivSqZeroExt.inr_mul_inr _ _ _

end TensorDescRetainedAxesTests
