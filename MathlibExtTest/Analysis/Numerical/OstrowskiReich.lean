/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.OstrowskiReich
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OstrowskiReichTest
open Matrix Filter Function
open scoped Topology

private def B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

private lemma sym : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma diagPos (i : Fin 2) : 0 < B i i := by fin_cases i <;> norm_num [B]
private lemma notPD : ¬ B.PosDef := by
  intro h; let x : Fin 2 → ℝ := ![1, -1]
  have nx : x ≠ 0 := by intro e; simpa [x] using congrFun e 0
  have eq := h.dotProduct_mulVec_pos nx
  norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, x, B] at eq

-- Positive diagonal is not enough: this symmetric indefinite matrix does not have
-- universal Gauss–Seidel convergence, despite its nonzero determinant.
example : ¬ (∀ b x₀ : Fin 2 → ℝ, ∃ x, B *ᵥ x = b ∧
    Tendsto (fun k : ℕ ↦ (B.gaussSeidelStep b)^[k] x₀) atTop (𝓝 x)) := by
  intro h
  apply notPD; apply ((ostrowski_reich B sym diagPos).1 1 zero_lt_one one_lt_two).mp
  have eq (b : Fin 2 → ℝ) : B.sorStep 1 b = B.gaussSeidelStep b := funext (sorStep_one B b)
  simpa [eq] using h

-- Even with the identity matrix, the upper endpoint is excluded, not just weights above it.
example : let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    ¬ (∀ b x₀ : Fin 1 → ℝ, ∃ x, A *ᵥ x = b ∧
      Tendsto (fun k : ℕ ↦ (A.sorStep 2 b)^[k] x₀) atTop (𝓝 x)) := by
  intro A h
  have pd : A.PosDef := PosDef.one
  have q := ((ostrowski_reich A (isHermitian_iff_isSymm.mp pd.isHermitian)
    (fun i ↦ by simp [A])).2 pd).2 2
  have impossible := q.mp (by simpa using h)
  linarith [impossible.2]

end OstrowskiReichTest
