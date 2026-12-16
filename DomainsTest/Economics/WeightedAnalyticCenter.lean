/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.WeightedAnalyticCenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for weighted analytic centers

The constraint `x₁ + x₂ = 1` on two variables, `A = (1 1)`, of full row rank:

* with the weights `(1, 1)`, the point `(1/2, 1/2)` is a weighted analytic center, by
  `x'₁ x'₂ ≤ 1/4`;
* with `l = 1`, the triple `x = (1, 0)`, `y = 1`, `s = (1, 1)` is a self-dual weighted analytic
  center, so `(1, 0)` is a weighted analytic center for the weights `(1, 0)`: `log x'₁ ≤ 0` on
  the feasible points with `x'₁ > 0`;
* the triple `x = (1/2, 1/2)`, `y = 0`, `s = 0` is also a self-dual weighted analytic center,
  with zero weights.
-/

open Matrix
open scoped NNReal

namespace DomainsTest.Economics.WeightedAnalyticCenter

open Domains.Economics

-- The constraint matrix `(1 1)`.
private noncomputable abbrev A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

-- `(1 1)` has full row rank: it has the right inverse `(1, 0)ᵀ`.
private theorem rank_A : A.rank = 1 := by
  refine le_antisymm (rank_le_height A) ?_
  have h : A * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A]
  have := rank_mul_le_left A (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)
  rwa [h, rank_one, Fintype.card_fin] at this

private noncomputable abbrev C := weightedAnalyticCenter A rank_A 1 le_rfl le_rfl

-- With the weights `(1, 1)`, the point `(1/2, 1/2)` is a weighted analytic center.
example : ![1 / 2, 1 / 2] ∈ C.1.1 ![1] ![1, 1] := by
  rw [C.2.1]
  refine ⟨?_, ?_, ?_, fun x' hx' hx'0 hpos => ?_⟩
  · ext i
    fin_cases i
    simp [A, mulVec, dotProduct]
    norm_num
  · intro j
    fin_cases j <;> norm_num
  · intro j _
    fin_cases j <;> norm_num
  · have h1 := hpos 0 (by norm_num)
    have h2 := hpos 1 (by norm_num)
    have hsum : x' 0 + x' 1 = 1 := by
      have := congrFun hx' 0
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using this
    have hfilter : (Finset.univ.filter fun j : Fin 2 => 0 < (![1, 1] : Fin 2 → ℝ≥0) j) =
        Finset.univ := by
      ext j
      fin_cases j <;> simp
    rw [hfilter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_one, one_mul]
    rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul (by norm_num) (by norm_num)]
    apply Real.log_le_log (mul_pos h1 h2)
    nlinarith [sq_nonneg (x' 0 - x' 1)]

-- With `l = 1`, `x = (1, 0)`, `y = 1` and `s = (1, 1)` form a self-dual weighted analytic center.
private theorem selfDual : (![1, 0], ![1], ![1, 1]) ∈ C.1.2 := by
  rw [C.2.2]
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · have : j = 0 := Fin.ext (by omega)
    subst this
    simp
  · have : j = 1 := Fin.ext (by have := j.2; omega)
    subst this
    simp
  · ext j
    fin_cases j <;> simp [A, mulVec, dotProduct]
  · ext i
    fin_cases i
    simp [A, mulVec, dotProduct]
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num

-- Hence `(1, 0)` is a weighted analytic center for the weights `(1, 0)`: every feasible point
-- with `x'₁ > 0` has `log x'₁ ≤ 0`.
example (x' : Fin 2 → ℝ) (hx' : A *ᵥ x' = ![1]) (hx'0 : 0 ≤ x') (h0 : 0 < x' 0) :
    Real.log (x' 0) ≤ 0 := by
  have hw : (![1, 0] : Fin 2 → ℝ≥0) =
      fun j : Fin 2 => if (j : ℕ) < 1 then (1 : ℝ≥0) else 0 := by
    ext j
    fin_cases j <;> simp
  obtain ⟨-, hc⟩ := weightedAnalyticCenter_of_selfDual A rank_A 1 le_rfl le_rfl _ _ _ selfDual
  have hmem := hc ![1, 0] (fun j hj => by
      have : j = 0 := Fin.ext (by omega)
      subst this
      simp)
    (fun j hj => by
      have : j = 1 := Fin.ext (by have := j.2; omega)
      subst this
      simp)
  rw [C.2.1] at hmem
  have hb : (fun i : Fin 1 => if (i : ℕ) < 1 then (1 : ℝ) else 0) = ![1] := by
    ext i
    fin_cases i
    simp
  rw [hb] at hmem
  have h := hmem.2.2.2 x' hx' hx'0 (fun j hj => by
    fin_cases j
    · exact h0
    · simp at hj)
  have hfilter : (Finset.univ.filter fun j : Fin 2 => 0 < (![1, 0] : Fin 2 → ℝ≥0) j) = {0} := by
    ext j
    fin_cases j <;> simp
  rw [hfilter, Finset.sum_singleton, Finset.sum_singleton] at h
  simpa using h

-- The triple `x = (1/2, 1/2)`, `y = 0`, `s = 0` is a self-dual weighted analytic center too.
example : (![1 / 2, 1 / 2], ![0], ![0, 0]) ∈ C.1.2 := by
  rw [C.2.2]
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · have : j = 0 := Fin.ext (by omega)
    subst this
    simp
  · have : j = 1 := Fin.ext (by have := j.2; omega)
    subst this
    simp
  · ext j
    fin_cases j <;> simp [A, mulVec, dotProduct]
  · ext i
    fin_cases i
    simp [A, mulVec, dotProduct]
    norm_num
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num

end DomainsTest.Economics.WeightedAnalyticCenter
