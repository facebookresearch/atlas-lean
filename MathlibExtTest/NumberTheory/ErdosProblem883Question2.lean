/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem883Question2

/-!
# Tests for the coprime tripartite graph threshold

The six residue classes give four vertices in the extremal example; adding
one vertex outside those classes can already give a coprime triangle.
-/

open MathlibExt.NumberTheory.ErdosProblem883Question2Wanted

example : erdosThreshold 6 = 4 := by decide

example : ContainsCompleteTripartite1LL {2, 3, 4, 5, 6} 1 := by
  exact ⟨5, {2}, {3}, by decide⟩

example (ell : ℕ) (h : 1 ≤ ell) : ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → erdosThreshold n < A.card → ContainsCompleteTripartite1LL A ell :=
  Statement_holds ell h
