/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AlternatingListFibonacci
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (A B : ℕ → ℤ) (c : ℤ) (rep : ∀ (X : Finset ℕ), X ⊆ range 5 →
    ∀ (Y : Finset ℕ), Y ⊆ range 5 → (0<c+(∑ j∈X,A j)-(∑ j∈Y,B j) ↔
      ∃ i ∈ X, ∀ j ∈ Y, j < i)) : 34≤A 4 ∧ 55≤B 4 := by
  have h := ((alternating_list_fibonacci 5).2 c A B rep).2 4 (by decide)
  exact h
