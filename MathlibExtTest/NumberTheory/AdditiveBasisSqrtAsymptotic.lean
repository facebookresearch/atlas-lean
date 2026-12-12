/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AdditiveBasisSqrtAsymptotic

/-!
# Tests for the additive-basis asymptotic refutation

The refutation implies a fixed positive discrepancy from one at arbitrarily large
indices. A four-element basis of `[0, 8]` also tests the finite-basis definition and
the minimum-cardinality definition.
-/

namespace MathlibExtTest.NumberTheory.AdditiveBasisSqrtAsymptotic

open MathlibExt.NumberTheory.AdditiveBasisSqrtAsymptoticWanted

example : ∃ ε > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
    ε ≤ dist ((optimalSize n : ℝ) / (2 * Real.sqrt n)) 1 := by
  have h := conjecture_refuted
  rw [conjecture, Metric.tendsto_atTop] at h
  push Not at h
  exact h

private theorem small_basis : IsAdditiveBasis {0, 1, 3, 4} 8 := by
  unfold IsAdditiveBasis
  decide

example : optimalSize 8 ≤ 4 := by
  classical
  apply Nat.find_min' (basisNonempty 8)
  exact ⟨{0, 1, 3, 4}, by decide, small_basis⟩

end MathlibExtTest.NumberTheory.AdditiveBasisSqrtAsymptotic
