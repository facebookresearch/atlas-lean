/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSmallGaps
import MathlibExt.NumberTheory.MaynardSmallGaps.AdmissibleTuples
import MathlibExt.NumberTheory.MaynardVariationalBounds

open Filter MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSmallGaps

-- Engelsma's admissible 105-tuple has diameter at most 600.
example : engelsmaTuple.card = 105 := card_engelsmaTuple

example : ∀ h ∈ engelsmaTuple, h ≤ 600 := le_600_of_mem_engelsmaTuple

-- Maynard's variational quantity for six shifts exceeds `2 / 0.971`.
example : (2 : ℝ) / 0.971 < maynardM 6 := by
  have := WantedExt.NumberTheory.MaynardVariationalBounds.two_thousand_div_971_lt_maynardM_six
  norm_num at this ⊢
  linarith

-- Bounded gaps between consecutive primes: `lim inf (p_{n+1} - p_n) < ∞`.
example : ∃ B : ℕ, ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ B :=
  WantedExt.NumberTheory.MaynardSmallGaps.frequently_nth_prime_add_sub_le_of_exists 1

-- With `m = 0` the gap `p_n - p_n` is zero, so the statement is trivial there.
example : ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + 0) - Nat.nth Nat.Prime n ≤ 0 := by
  simpa using (Filter.frequently_atTop.mpr fun a => ⟨a, le_rfl, trivial⟩ :
    ∃ᶠ _n : ℕ in atTop, True)
