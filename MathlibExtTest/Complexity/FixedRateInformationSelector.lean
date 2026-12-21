/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedRateInformationSelector
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (p f : I → ℝ) (pos : ∀ i, 0 < p i)
    (unit : (∑ i, p i) = 1) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (i j : I) (ne : f i ≠ f j) :
    ∃ x y : I → ℝ, (∑ k, p k * x k) = u ∧ (∑ k, p k * y k) = u ∧
      (∑ k, p k * x k * f k) < ∑ k, p k * y k * f k := by
  obtain ⟨c, feasible, _, change⟩ := fixed_rate_information_selector p f pos unit u hu
  let sig := fun z : ℝ => Real.exp z / (1 + Real.exp z)
  let x := fun (b : ℝ) k => sig (c b + b * f k)
  obtain ⟨w, var, eq⟩ := change 0 1 zero_lt_one
  refine ⟨x 0, x 1, (feasible 0).1.2, (feasible 1).1.2, ?_⟩
  have strict := fun h => ne ((eq.mp h) i j)
  apply lt_of_le_of_ne _ (Ne.symm strict)
  have bd : 0 ≤ ((∑ k, p k * x 1 k * f k) - ∑ k, p k * x 0 k * f k) / (1-0) := by
    rw [var]; exact sum_nonneg (fun k _ => mul_nonneg (w k).le (sq_nonneg _))
  change (∑ k, p k * x 0 k * f k) ≤ ∑ k, p k * x 1 k * f k
  simpa using bd
