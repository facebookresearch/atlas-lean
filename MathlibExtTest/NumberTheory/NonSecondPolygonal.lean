/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ComplementarySequences

/-!
# Tests for non-second-polygonal numbers
-/

open MetaMathlibExt

-- The first second-hexagonal values are 3 and 10, so the first non-values are 1, 2 and 4.
-- Check them by counting, independently of the square-root formula.
example :
    let f := fun j : ℕ => ((6 - 2) * j ^ 2 + (6 - 4) * j) / 2
    nthNonValue f 1 = 1 ∧ nthNonValue f 2 = 2 ∧ nthNonValue f 3 = 4 := by
  intro f
  have hgap (j : ℕ) (_ : 1 ≤ j) : f j + j ≤ f (j + 1) := by
    change (4 * j ^ 2 + 2 * j) / 2 + j ≤ (4 * (j + 1) ^ 2 + 2 * (j + 1)) / 2
    rw [show 4 * (j + 1) ^ 2 + 2 * (j + 1) = 4 * j ^ 2 + 2 * j + (8 * j + 6) by ring]
    omega
  have h := nthNonValue_eq_one_step f (by decide) hgap
  exact ⟨(h 1 (by decide)).trans (by decide), (h 2 (by decide)).trans (by decide),
    (h 3 (by decide)).trans (by decide)⟩

-- These indices hit s = 0, equality at the threshold, and strict inequality at s = 1.
example :
    let f := fun j : ℕ => ((6 - 2) * j ^ 2 + (6 - 4) * j) / 2
    nthNonValue f 1 = 1 ∧ nthNonValue f 2 = 2 ∧ nthNonValue f 3 = 4 := by
  intro f
  have h := nthNonValue_secondPolygonal 6 (by decide)
  exact ⟨(h 1 (by decide)).trans (by decide), (h 2 (by decide)).trans (by decide),
    (h 3 (by decide)).trans (by decide)⟩
