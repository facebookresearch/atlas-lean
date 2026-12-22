/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
meta import Mathlib.Tactic.NormNum

/-!
A weighted column followed by the diagonal pullback scales a dual-number coefficient
by the sum of the weights. The column, sum, and rank-one scaling are read separately.
-/

open CategoryTheory AugmentedWeilAlgebra

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.SquareZeroWeightedSum

private abbrev W (r : ℕ) := finiteSquareZero.{0} ℚ r

private def input : (W 1).carrier := ULift.up (7, fun _ ↦ (5 : ℚ))

private def column : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun i ↦ (if i = 0 then (2 : ℚ) else -3) • LinearMap.proj 0

private def sumDirections : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  let coord (i : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i
  LinearMap.pi fun _ ↦ coord 0 + coord 1

private def negativeScale : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  (-1 : ℚ) • LinearMap.id

private abbrev columnValue : (W 2).carrier :=
  (forgetToCommAlgCat.map (finiteSquareZeroMap ℚ column)).hom input

private abbrev sumValue : (W 1).carrier :=
  (forgetToCommAlgCat.map (finiteSquareZeroMap ℚ sumDirections)).hom columnValue

private abbrev scaleValue : (W 1).carrier :=
  (forgetToCommAlgCat.map (finiteSquareZeroMap ℚ negativeScale)).hom input

private def readTwo (z : (W 2).carrier) : ℚ × ℚ × ℚ := (z.down.fst, z.down.snd 0, z.down.snd 1)
private def readOne (z : (W 1).carrier) : ℚ × ℚ := (z.down.fst, z.down.snd 0)

private theorem column_read : readTwo columnValue = (7, 10, -15) := by
  simp only [readTwo, finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  simp only [column, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  change ((7 : ℚ), 2 * 5, (-3) * 5) = _
  norm_num

/-- The two weighted directions are distinct and nonzero; the scalar is unchanged. -/
example : readTwo columnValue = (7, 10, -15) := column_read

/-- Apply the all-ones row to the actual output of the column. -/
example : readOne sumValue = (7, -5) := by
  have step : readOne sumValue = (columnValue.down.fst,
      columnValue.down.snd 0 + columnValue.down.snd 1) := by
    refine (congrArg (fun z : TrivSqZeroExt ℚ (Fin 1 → ℚ) ↦ (z.fst, z.snd 0))
      (finiteSquareZeroMap_apply ℚ sumDirections columnValue)).trans ?_
    simp only [TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, sumDirections,
      LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply]
  have h := congrArg (fun t : ℚ × ℚ × ℚ ↦ (t.1, t.2.1 + t.2.2)) column_read
  exact step.trans (h.trans (by norm_num))

/-- Apply multiplication by the sum of the weights to the original rank-one input. -/
example : readOne scaleValue = (7, -5) := by
  simp only [readOne, finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  simp only [negativeScale, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul]
  change ((7 : ℚ), (-1) * 5) = _
  norm_num

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.SquareZeroWeightedSum
