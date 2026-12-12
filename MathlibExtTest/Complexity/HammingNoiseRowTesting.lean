/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HammingNoiseRowTesting
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open scoped symmDiff

example (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (A : Finset (Finset (Fin n))) :
    let w := fun k : ℕ => p^k*(1-p)^(n-k)
    (∑ z ∈ A, (w ((∅ : Finset (Fin n)) ∆ z).card - w ((univ : Finset (Fin n)) ∆ z).card)) ≤
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (if k < n-k then w k - w (n-k) else 0) := by
  have h := hamming_noise_row_testing n p hp
  exact ((h.2.1 ∅ univ).2 ⟨A,rfl⟩).trans_eq h.2.2
