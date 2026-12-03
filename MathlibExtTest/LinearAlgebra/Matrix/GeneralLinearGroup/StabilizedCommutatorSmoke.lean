/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Whitehead
import MathlibExt.Topology.Algebra.Group.Matrix.GeneralLinearGroup
import MathlibExt.Topology.Algebra.Group.Matrix.KernelPaddedCommutator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Stabilized noncommuting matrix units

The actual elementary matrices E₀₁(2) and E₁₀(3) over ℚ do not commute. Their
commutator is [[43,-12],[18,-5]], and the public stabilization and Whitehead
constructions preserve its entries and put its doubled block in the elementary
subgroup. Product coefficients and the empty-index boundary use the same public
constructors. All examples are importing consumers of the general API.
-/

noncomputable section

open Matrix
open scoped commutatorElement

namespace StabilizedCommutatorSmoke

private def upper : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.elementary 0 1 (by decide) 2

private def lower : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.elementary 1 0 (by decide) 3

private lemma upper_mul_lower :
    ((upper * lower : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![7, 2; 3, 1] := by
  simp only [Matrix.GeneralLinearGroup.coe_mul,
    upper, lower, Matrix.GeneralLinearGroup.coe_elementary]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply]

/-- The chosen elementary units have genuinely different multiplication orders. -/
example : upper * lower ≠ lower * upper := by
  intro h
  have hentry := congrArg
    (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  simp only [Matrix.GeneralLinearGroup.coe_mul,
    upper, lower, Matrix.GeneralLinearGroup.coe_elementary] at hentry
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply] at hentry

private lemma commutator_matrix :
    ((⁅upper, lower⁆ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![43, -12; 18, -5] := by
  rw [commutatorElement_def]
  simp only [upper, lower, Matrix.GeneralLinearGroup.elementary_inv,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_elementary]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply]

/-- The explicit commutator is computed from the two public elementary units. -/
example :
    ((⁅upper, lower⁆ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![43, -12; 18, -5] :=
  commutator_matrix

/-- Its determinant is one although its off-diagonal entries are nonzero. -/
example :
    Matrix.det ((⁅upper, lower⁆ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  rw [commutator_matrix]
  norm_num [Matrix.det_fin_two]

/-- Successor stabilization retains the actual upper elementary coordinate. -/
example :
    (((Matrix.GeneralLinearGroup.stabilization ℚ upper) : GL (Fin 3) ℚ) :
      Matrix (Fin 3) (Fin 3) ℚ) =
      !![1, 2, 0; 0, 1, 0; 0, 0, 1] := by
  simp only [upper, Matrix.GeneralLinearGroup.stabilization_elementary,
    Matrix.GeneralLinearGroup.coe_elementary]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.single, Matrix.one_apply]

/-- The public Whitehead factorization places this padded commutator in E₄(ℚ). -/
example :
    Matrix.GeneralLinearGroup.reindexedDiagCommutatorUnit 2 ℚ upper lower ∈
      Matrix.GeneralLinearGroup.elementarySubgroup (Fin 4) ℚ := by
  exact Matrix.GeneralLinearGroup.reindexedDiagCommutatorUnit_mem 2 ℚ upper lower

/-- Product coefficients retain the distinct upper and lower entries. -/
example :
    let g := (Matrix.GeneralLinearGroup.prodSemiringEquiv
      (R := ℚ) (S := ℚ) (Fin 2)).symm (upper, lower)
    (g : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) 0 1 = (2, 0) ∧
      (g : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) 1 0 = (0, 3) := by
  dsimp only
  simp [Matrix.GeneralLinearGroup.coe_prodSemiringEquiv_symm_apply,
    upper, lower, Matrix.GeneralLinearGroup.coe_elementary, Matrix.single]

/-- Stabilization of the empty matrix produces the one-by-one identity. -/
example :
    Matrix.GeneralLinearGroup.stabilization ℚ (1 : GL (Fin 0) ℚ) =
      (1 : GL (Fin 1) ℚ) := by
  exact (Matrix.GeneralLinearGroup.stabilization (n := 0) ℚ).map_one

end StabilizedCommutatorSmoke
