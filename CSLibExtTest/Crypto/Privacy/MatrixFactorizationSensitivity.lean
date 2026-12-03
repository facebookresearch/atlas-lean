/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Privacy.MatrixFactorizationSensitivity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests of single-row Frobenius sensitivity

The signed rectangular example attains the bound. Changing two rows instead violates it, and
summing signed coordinates before squaring does not compute the Frobenius norm.
-/

open Cslib.Crypto.Privacy
open scoped Matrix.Norms.Frobenius

local notation "C₀" => (!![3, 0; 4, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℝ)
local notation "G₀" => (!![7, -6; 9, 7] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "H₀" => (!![10, -10; 9, 7] : Matrix (Fin 2) (Fin 2) ℝ)

-- The row difference is (-3, 4); neither entire data matrix needs a per-row norm bound of 5.
private theorem sharp_adjacent : rowL2Adj 5 G₀ H₀ := by
  refine ⟨0, ?_, ?_⟩
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  · norm_num [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]

-- The columns have norms 5 and 1. The maximum is attained by the changed row's column.
private theorem sharp_max : maxColumnL2Norm C₀ = 5 := by
  let f (j : Fin 2) := ‖WithLp.toLp 2 (Matrix.col C₀ j)‖
  have h₀ : f 0 = 5 := by
    norm_num [f, Matrix.col, PiLp.norm_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs]
  have h₁ : f 1 = 1 := by
    norm_num [f, Matrix.col, PiLp.norm_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs]
  change Finset.univ.sup' Finset.univ_nonempty f = 5
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    fin_cases j
    · exact h₀.le
    · exact h₁.le.trans (by norm_num)
  · exact h₀.ge.trans (Finset.le_sup' f (Finset.mem_univ 0))

-- No neighbouring pair exceeds 25, and the signed pair above attains it. Compute its six
-- entries independently of the bound, then use the bound on arbitrary neighbours.
example : IsGreatest {r : ℝ | ∃ G H : Matrix (Fin 2) (Fin 2) ℝ,
    rowL2Adj 5 G H ∧ r = ‖C₀ * G - C₀ * H‖} 25 := by
  constructor
  · refine ⟨G₀, H₀, sharp_adjacent, ?_⟩
    norm_num [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, Matrix.sub_apply]
  · rintro r ⟨G, H, hadj, rfl⟩
    simpa only [sharp_max, show (5 : ℝ) * 5 = 25 by norm_num] using
      row_adjacent_frobenius_le_max_column_norm C₀ (by norm_num : (0 : ℝ) ≤ 5) hadj

local notation "S" => (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)))
local notation "U" => (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)))

-- Each of the two rows changes by exactly 1, but there is no single witness row.
example : (∀ j : Fin 2, ‖WithLp.toLp 2 (U j - (0 : Matrix (Fin 2) (Fin 1) ℝ) j)‖ = 1) ∧
    ¬ rowL2Adj 1 U 0 := by
  constructor
  · intro j
    norm_num [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  · rintro ⟨i, hoff, -⟩
    fin_cases i
    · have h := congrFun (hoff 1 (by decide)) 0
      norm_num at h
    · have h := congrFun (hoff 0 (by decide)) 0
      norm_num at h

-- Dropping the single-row restriction would give the false inequality 2 ≤ 1.
example : maxColumnL2Norm S * 1 < ‖S * U - S * (0 : Matrix (Fin 2) (Fin 1) ℝ)‖ := by
  have hmax : maxColumnL2Norm S = 1 := by
    simp [maxColumnL2Norm, PiLp.norm_eq_of_L2, Matrix.col]
  rw [hmax]
  norm_num [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Matrix.mul_apply,
    Fin.sum_univ_one, Fin.sum_univ_two]

-- A signed row cancels in a sum, but its two squares both contribute to the Frobenius norm.
example : let M : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    (∑ j, M 0 j) = 0 ∧ ‖M‖ ^ 2 = 2 := by
  dsimp only
  constructor <;> norm_num [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two,
    Fin.sum_univ_one, Fin.sum_univ_two, Real.norm_eq_abs]

-- Equal databases are neighbours at every nonnegative radius, including a strictly positive one.
example {n d : ℕ} [NeZero n] (G : Matrix (Fin n) (Fin d) ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    rowL2Adj ζ G G := by
  refine ⟨0, fun _ _ ↦ rfl, ?_⟩
  simpa using hζ

-- Conversely, even the witness row must agree at radius zero.
example {n d : ℕ} {G H : Matrix (Fin n) (Fin d) ℝ} (h : rowL2Adj 0 G H) : G = H := by
  obtain ⟨i, hoff, hrow⟩ := h
  have hz := norm_eq_zero.mp (le_antisymm hrow (norm_nonneg _))
  have hi : G i = H i := sub_eq_zero.mp (congrArg WithLp.ofLp hz)
  ext j t
  by_cases heq : j = i
  · subst j
    exact congrFun hi t
  · exact congrFun (hoff j heq) t

-- A zero measurement factor has maximum column norm zero and loses every input change.
example {k n d : ℕ} [NeZero n] (G H : Matrix (Fin n) (Fin d) ℝ) :
    let C : Matrix (Fin k) (Fin n) ℝ := 0
    maxColumnL2Norm C = 0 ∧ ‖C * G - C * H‖ = 0 := by
  have hc (j : Fin n) : Matrix.col (0 : Matrix (Fin k) (Fin n) ℝ) j = 0 := rfl
  simp [maxColumnL2Norm, hc]
