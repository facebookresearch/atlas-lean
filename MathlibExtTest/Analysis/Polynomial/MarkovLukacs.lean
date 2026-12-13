/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.MarkovLukacs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MarkovLukacsTest
open Polynomial Set

-- A quartic with both endpoint zeros and an interior double root forces A to vanish at ±1.
example : let p : ℝ[X] := (1 - X ^ 2) * (X - C (1 / 3)) ^ 2
    ∃ A B : ℝ[X], A.natDegree ≤ 2 ∧ (B = 0 ∨ B.natDegree < 2) ∧
      p = A ^ 2 + (1 - X ^ 2) * B ^ 2 ∧ A.eval 1 = 0 ∧ A.eval (-1) = 0 := by
  let p : ℝ[X] := (1 - X ^ 2) * (X - C (1 / 3)) ^ 2
  obtain ⟨A, B, ha, hb, e⟩ := (markov_lukacs_even p 2 (by dsimp [p]; compute_degree)).mp (by
    intro t ht; simp only [p, eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X]
    apply mul_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ 1 + t by linarith [ht.1]) (show 0 ≤ 1 - t by linarith [ht.2])])
  have h := congrArg (eval 1) e; have j := congrArg (eval (-1)) e
  norm_num [p] at h j; exact ⟨A, B, ha, hb, e, by nlinarith, by nlinarith⟩

-- A cubic with an endpoint root and a nonreal pair: the opposite weight forces B(-1)=0.
example : let p : ℝ[X] := (1 + X) * (X ^ 2 + 1)
    ∃ A B : ℝ[X], A.natDegree ≤ 1 ∧ B.natDegree ≤ 1 ∧
      p = (1 + X) * A ^ 2 + (1 - X) * B ^ 2 ∧ B.eval (-1) = 0 := by
  let p : ℝ[X] := (1 + X) * (X ^ 2 + 1)
  obtain ⟨A, B, ha, hb, e⟩ := (markov_lukacs_odd p 1 (by dsimp [p]; compute_degree)).mp (by
    intro t ht; simp only [p, eval_mul, eval_add, eval_X, eval_one, eval_pow]
    exact mul_nonneg (by linarith [ht.1]) (by positivity))
  have h := congrArg (eval (-1)) e; norm_num [p] at h
  exact ⟨A, B, ha, hb, e, h⟩

-- The even n=0 certificate really has B=0, not merely natDegree B=0.
example : ∃ A B : ℝ[X], B = 0 ∧ C 9 = A ^ 2 + (1 - X ^ 2) * B ^ 2 := by
  obtain ⟨A, B, _, h, e⟩ := (markov_lukacs_even (C 9) 0 (by simp)).mp (by simp)
  exact ⟨A, B, h.resolve_right (by omega), e⟩

end MarkovLukacsTest
