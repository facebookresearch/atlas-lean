/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.OeisA78590

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Pow

/-!
# Tests for OEIS A078590

The initial steps satisfy exact divisibility, while `conjecture_holds` implies
that some step with `n ≥ 7` fails.

Source: OEIS A078590 (B. Cloitre, 2002), https://oeis.org/A078590.
-/

namespace MathlibExtTest.NumberTheory.OeisA78590

open MathlibExt.NumberTheory.OeisA78590Wanted

attribute [local instance 2000] instPowNat

private theorem initial_steps (n : ℕ) (hn : 3 ≤ n) (hupper : n ≤ 6) :
    a (n - 2) ∣ 2 ^ a (n - 1) + 1 := by
  interval_cases n <;> norm_num [a, Nat.dvd_iff_mod_eq_zero]

example : a 5 = 171 ∧ a 6 % 18 = 3 := by
  norm_num [a]

example : ∃ n : ℕ, 7 ≤ n ∧ ¬ a (n - 2) ∣ 2 ^ a (n - 1) + 1 := by
  classical
  by_contra h
  apply conjecture_holds
  intro n hn
  by_cases hlarge : 7 ≤ n
  · by_contra hfail
    exact h ⟨n, hlarge, hfail⟩
  · exact initial_steps n hn (by omega)

end MathlibExtTest.NumberTheory.OeisA78590
