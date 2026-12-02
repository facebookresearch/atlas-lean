/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121
import Mathlib.Order.Interval.Finset.Nat

open MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121Wanted

-- At N = 6 the whole interval is not admissible: 1 * 2 * 3 * 4 * 6 = 12².
example : maxSquareProductFree 5 6 < 6 := by
  obtain ⟨A, hA, hfree, hcard⟩ := maxSquareProductFree_five_attained 6
  by_contra! h
  have hIcc : (Finset.Icc 1 6 : Finset ℕ).card = 6 := by decide
  have hEq : A = Finset.Icc 1 6 := Finset.eq_of_subset_of_card_le hA (by
    rw [hIcc, hcard]
    exact h)
  subst A
  let S : Finset ℕ := {1, 2, 3, 4, 6}
  exact hfree S (by decide) (by decide) ⟨12, by decide⟩

example : ¬ fiveProductFreeAlmostFull := fiveProductFreeAlmostFull_refuted

example : ¬ oddProductFreeAlmostFull := oddProductFreeAlmostFull_refuted
