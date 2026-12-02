/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShortEgyptianFractionsGreedy
import Mathlib.Tactic.NormNum

/-! # Tests for greedy Egyptian expansions -/

open EgyptianFraction

-- An unreduced input still has a strictly increasing expansion of the reduced value.
example : ∃ ns : List ℕ, ns.Pairwise (· < ·) ∧ (∀ n ∈ ns, 2 ≤ n) ∧
    (ns.map fun n => (1 : ℚ) / n).sum = 3 / 7 := by
  obtain ⟨ns, hs, hn, hsum⟩ := exists_expansion_of_proper_rational 6 14 (by decide) (by decide)
  exact ⟨ns, hs, hn, hsum.trans (by norm_num)⟩

-- In particular, expansions of a positive rational cannot have an empty denominator list.
example : ∃ ns : List ℕ, ns ≠ [] ∧ (ns.map fun n => (1 : ℚ) / n).sum = 1 / 2 := by
  obtain ⟨ns, _, _, hsum⟩ := exists_expansion_of_proper_rational 1 2 (by decide) (by decide)
  refine ⟨ns, ?_, hsum⟩
  rintro rfl
  norm_num at hsum
