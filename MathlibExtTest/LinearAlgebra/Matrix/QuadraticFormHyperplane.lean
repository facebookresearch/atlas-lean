/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.QuadraticFormHyperplane
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for quadratic-form minimization on a hyperplane -/

open Matrix
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)

private abbrev identity₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
private abbrev normal : Fin 2 → ℝ := ![2, 0]

-- At level -6 the first coordinate is fixed at -3. The inverse and optimum are computed directly.
example :
    let d := normal ⬝ᵥ (identity₂⁻¹ *ᵥ normal)
    let x₀ := (-6 / d) • (identity₂⁻¹ *ᵥ normal)
    d = 4 ∧ x₀ = ![-3, 0] ∧ normal ⬝ᵥ x₀ = -6 ∧ quadForm identity₂ x₀ = 9 := by
  have hd : normal ⬝ᵥ (identity₂⁻¹ *ᵥ normal) = 4 := by
    norm_num [normal, identity₂, Fin.sum_univ_two, dotProduct]
  dsimp only
  rw [hd]
  have hx : (-6 / (4 : ℝ)) • (identity₂⁻¹ *ᵥ normal) = ![-3, 0] := by
    ext i
    fin_cases i <;> norm_num [normal, identity₂]
  rw [hx]
  norm_num [normal, identity₂, Fin.sum_univ_two, quadForm, dotProduct]

example (x : Fin 2 → ℝ) (hx : normal ⬝ᵥ x = -6) :
    9 ≤ quadForm identity₂ x ∧ (quadForm identity₂ x = 9 ↔ x = ![-3, 0]) := by
  have hx₀ : x 0 = -3 := by
    norm_num [normal, dotProduct, Fin.sum_univ_two] at hx
    linarith
  have hv : quadForm identity₂ x = 9 + x 1 ^ 2 := by
    norm_num [identity₂, quadForm, dotProduct, Fin.sum_univ_two, hx₀, pow_two]
  rw [hv]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  constructor
  · intro h
    have hz : x 1 ^ 2 = 0 := by linarith
    have hx₁ : x 1 = 0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hz
    ext i
    fin_cases i <;> simp [hx₀, hx₁]
  · rintro rfl
    norm_num

-- Zero level is allowed, and its optimizer is zero.
example (x : Fin 2 → ℝ) (hx : normal ⬝ᵥ x = 0) :
    quadForm identity₂ x = (x 1) ^ 2 := by
  have hx₀ : x 0 = 0 := by
    norm_num [normal, dotProduct, Fin.sum_univ_two] at hx
    linarith
  simp [identity₂, quadForm, dotProduct, Fin.sum_univ_two, hx₀, pow_two]

-- Client: a different feasible point at level zero is strictly worse.
example : 0 < quadForm identity₂ ![0, 1] := by
  have hn : normal ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    norm_num [normal] at h₀
  have h := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).quadForm_min_on_dotProduct_eq hn 0
  dsimp only at h
  simp only [zero_div, zero_smul] at h
  have hpair := h.2.2.2 ![0, 1] (by norm_num [normal, dotProduct, Fin.sum_univ_two])
  have hne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro he
    have h₁ := congrFun he 1
    norm_num at h₁
  have hzero : quadForm identity₂ 0 = 0 := by simp [quadForm]
  calc
    0 = quadForm identity₂ 0 := hzero.symm
    _ < quadForm identity₂ ![0, 1] := lt_of_le_of_ne hpair.1 (Ne.symm (mt hpair.2.mp hne))
