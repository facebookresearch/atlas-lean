/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShortEgyptianFractionsPrescribedDenominator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open scoped BigOperators

-- These are direct certificates, not applications of the existence theorem.
example : StrictMono (![2, 5, 6, 12, 20] : Fin 5 → ℕ) ∧
    (∑ i : Fin 5, (1 : ℚ) / (![2, 5, 6, 12, 20] : Fin 5 → ℕ) i) = 1 := by
  refine ⟨by decide, ?_⟩
  norm_num [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]

example : StrictMono (![2, 4, 8, 12, 24] : Fin 5 → ℕ) ∧
    (∑ i : Fin 5, (1 : ℚ) / (![2, 4, 8, 12, 24] : Fin 5 → ℕ) i) = 1 := by
  refine ⟨by decide, ?_⟩
  norm_num [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]

example : ∃ k : ℕ, ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
    (∑ i : Fin k, (1 : ℚ) / n i) = 1 ∧ ∃ i, n i = 8 :=
  EgyptianFraction.exists_expansion_one_with_denominator 8 (by decide)
