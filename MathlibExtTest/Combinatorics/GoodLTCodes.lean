/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.GoodLTCodes

import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for good locally testable codes

`theorem_1_2` at `ρ = 1 / 2`: a binary code of length at least `100` and rate at least `1 / 2`
with a local tester, and a positive lower bound on the normalised distances of the family.
-/

open NNReal MathlibExt.Combinatorics.GoodLTCodesWanted.GoodLTC

namespace MathlibExtTest.Combinatorics.GoodLTCodes

/-- `theorem_1_2` at `ρ = 1 / 2` gives a binary code of length at least `100` and rate at least
`1 / 2` with a `κ`-local tester making at most `q` queries, `κ ≠ 0`. -/
example : ∃ q, ∃ κ ≠ 0, ∃ n ≥ 100, ∃ C : BinaryCode n,
    Nonempty (LTC q κ C) ∧ (1 / 2 : ℝ) ≤ rate C := by
  obtain ⟨q, κ, hκ, n, 𝒞, ⟨hn, -⟩, h⟩ := theorem_1_2 (1 / 2) (by norm_num)
  obtain ⟨i, hi⟩ := (Filter.tendsto_atTop.1 hn 100).exists
  refine ⟨q, κ, hκ, n i, hi, 𝒞 i, (h i).1, ?_⟩
  have := (h i).2
  norm_num at this ⊢
  exact this

/-- The codes of `theorem_1_2` at `ρ = 1 / 2` have normalised distance bounded below by a
positive constant. -/
example : ∃ (n : ℕ → ℕ) (𝒞 : (i : ℕ) → BinaryCode (n i)), ∃ ε > 0,
    ∀ i, ε ≤ normalisedDistance (𝒞 i) := by
  obtain ⟨-, -, -, n, 𝒞, ⟨-, ε, hε, h⟩, -⟩ := theorem_1_2 (1 / 2) (by norm_num)
  exact ⟨n, 𝒞, ε, hε, fun i => (h i).2⟩

end MathlibExtTest.Combinatorics.GoodLTCodes

end
