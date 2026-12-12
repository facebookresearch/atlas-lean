/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.DependentRandomChoiceSelection
import Mathlib.Tactic.FinCases

/-!
# Tests for the selection step of dependent random choice
-/

namespace AdditiveCombinatorics.DependentRandomChoice

open Finset

/-- The weight clause alone can pin the selection down: with one weight vanishing, only the
index of positive weight clears the threshold. -/
example :
    ∃ i ∈ ({0, 1} : Finset ℕ), (if i = 0 then (0 : ℝ) else 1) = 0 := by
  obtain ⟨i, hi, hbig, -⟩ := exists_large_product_and_small_cost ({0, 1} : Finset ℕ)
    (fun j => if j = 0 then (1 : ℝ) else 0) (fun _ => (1 : ℝ))
    (fun j => if j = 0 then (0 : ℝ) else 1)
    (by intro j _; split <;> norm_num)
    (by intro j _; norm_num)
    (by intro j _; split <;> norm_num)
    (by norm_num)
  refine ⟨i, hi, ?_⟩
  fin_cases hi
  · norm_num
  · exfalso
    norm_num at hbig

/-- The cost clause alone can pin the selection down: with equal weights every index clears the
threshold, and the index carrying all of the cost exceeds its share of it. -/
example :
    ∃ i ∈ ({0, 1, 2} : Finset ℕ), (if i = 2 then (1 : ℝ) else 0) = 0 := by
  obtain ⟨i, hi, -, hcost⟩ := exists_large_product_and_small_cost ({0, 1, 2} : Finset ℕ)
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun j => if j = 2 then (1 : ℝ) else 0)
    (by intro j _; norm_num)
    (by intro j _; norm_num)
    (by intro j _; split <;> norm_num)
    (by norm_num)
  refine ⟨i, hi, ?_⟩
  fin_cases hi
  · norm_num
  · norm_num
  · exfalso
    norm_num at hcost

end AdditiveCombinatorics.DependentRandomChoice
