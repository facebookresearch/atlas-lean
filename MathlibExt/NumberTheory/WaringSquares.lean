/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The Waring number for squares

## References

* M. A. Bennett, [*An ideal Waring problem with restricted summands*](https://www.math.ubc.ca/~bennett/Be-AA-1994.pdf#page=1),
  Acta Arith. 66 (1994), §1, p. 125, equation (1) and the verified range below it.
-/

/-- **Exact order of the squares as an additive basis.** The least $s$ such that every
nonnegative integer is a sum of $s$ squares of nonnegative integers is $4$.

Source: Michael A. Bennett, [*An ideal Waring problem with restricted summands*](https://www.math.ubc.ca/~bennett/Be-AA-1994.pdf#page=1),
§1, p. 125, equation (1) and the verified range, with $k=2$; zero squares pad shorter sums. -/
public theorem Nat.isLeast_waring_squares :
    IsLeast {s : ℕ | ∀ n : ℕ, ∃ x : Fin s → ℕ, n = ∑ i, x i ^ 2} 4 := by
  constructor
  · intro n
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
    exact ⟨![a, b, c, d], by simpa [Fin.sum_univ_succ, add_assoc] using h.symm⟩
  · intro s hs
    by_contra! hlt
    obtain ⟨x, hx⟩ := hs 7
    have hmod : (7 : ZMod 8) = ∑ i, (x i : ZMod 8) ^ 2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod 8) hx
    have hbad : ∀ f : Fin s → ZMod 8, (7 : ZMod 8) ≠ ∑ i, f i ^ 2 := by
      interval_cases s <;> decide +kernel
    exact hbad _ hmod
