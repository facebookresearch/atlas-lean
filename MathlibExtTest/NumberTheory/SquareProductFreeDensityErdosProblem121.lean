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

-- The extremal definition includes the whole interval when fewer than five
-- integers are available, even though asymptotic fullness is false.
example : maxSquareProductFree 5 4 = 4 := by
  have hcard : (Finset.Icc 1 4 : Finset ℕ).card = 4 := by decide
  have hupper : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 4 → A.card ≤ 4 :=
    fun A hA => hcard ▸ Finset.card_le_card hA
  unfold maxSquareProductFree
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨A, hA, _, rfl⟩
    exact hupper A hA
  · refine le_csSup ⟨4, ?_⟩ ?_
    · rintro _ ⟨A, hA, _, rfl⟩
      exact hupper A hA
    · refine ⟨Finset.Icc 1 4, Finset.Subset.rfl, ?_, hcard⟩
      intro S hS hfive
      have := hupper S hS
      omega

example : ¬ fiveProductFreeAlmostFull := fiveProductFreeAlmostFull_refuted
