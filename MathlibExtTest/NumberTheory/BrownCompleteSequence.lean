/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BrownCompleteSequence

open MathlibExt.NumberTheory Finset

-- Distinct indices may contribute equal values.
example : ∀ m : ℕ, 0 < m → ∃ s : Finset ℕ, (∑ _i ∈ s, 1) = m := by
  apply (complete_sequence_iff_prefix_bound (fun _ ↦ 1) monotone_const (by simp)).2
  simp

-- Starting with one is not enough: the sequence 1, 3, 5, ... misses two.
example : ¬ ∀ m : ℕ, 0 < m → ∃ s : Finset ℕ, ∑ i ∈ s, (2 * i + 1) = m := by
  intro h
  have H := (complete_sequence_iff_prefix_bound (fun i ↦ 2 * i + 1)
    (fun i j hab ↦ by change 2 * i + 1 ≤ 2 * j + 1; omega) (fun _ ↦ by omega)).1 h
  have hh := H.2 0
  simp at hh

#print axioms complete_sequence_iff_prefix_bound
