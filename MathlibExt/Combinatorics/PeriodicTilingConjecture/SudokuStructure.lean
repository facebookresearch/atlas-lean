/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.TwoAdic

/-!
# The structure of Sudoku solutions

Section 9 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): for `q = 2^s₀` large enough and board width `N = q²`, every Sudoku
solution with good columns is non-periodic (Theorem 7.8).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

/-- **Non-periodicity of Sudoku solutions with good columns** (Greenfeld–Tao, Theorem 7.8): for
some `s₀ ≥ 1`, with `q = 2^s₀` and `N = q²`, no Sudoku solution with good columns is
periodic. -/
theorem sudoku_not_periodic : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ F : ℕ → ℤ → ZMod (2 ^ s₀),
    IsSudoku s₀ (2 ^ (2 * s₀)) F → HasGoodColumns s₀ (2 ^ (2 * s₀)) F →
      ¬ IsPeriodicSudoku (2 ^ (2 * s₀)) F := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
