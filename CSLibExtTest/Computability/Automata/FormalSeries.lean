/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for formal power series on a free monoid
-/
module

import CSLibExt.Computability.Automata.FormalSeries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for formal power series on a free monoid

Series over `ℕ` on the letters `a` and `b`: the Cauchy product does not commute, counts
factorizations and treats the empty word as a factor; the unit is the characteristic series of
the empty word; powers of a proper series vanish on short words while those of a non-proper
one do not; iteration of proper series; characteristic series and the Hadamard product;
monomials, including the letter and empty-word monomials.
-/

namespace Cslib.Automata.FormalSeries.Test

open FreeMonoid TotalMonoidAlgebra

/-- Letters `a` and `b`. -/
inductive Letter
  | a
  | b
  deriving DecidableEq

open Letter

/-- The letter monomial `1 a`. -/
abbrev x : FormalSeries ℕ Letter := single (ofList [a]) 1

/-- The letter monomial `1 b`. -/
abbrev y : FormalSeries ℕ Letter := single (ofList [b]) 1

/-- Evaluate a coefficient of a concrete series on a concrete word: expand Cauchy products over
the factorizations, powers, iterations and monomials, then decide the remaining word equalities
and arithmetic. -/
macro "series_decide" : tactic => `(tactic| (
  simp only [coeff_mul_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, coeff_single,
    Pi.single_apply, coeff_add, coeff_one, pow_succ, pow_zero, iteration, hadamard, charSeries,
    Finset.sum_range_succ, Finset.sum_range_zero, IsProper, support, Set.mem_ofPred_eq,
    toList_ofList, List.length_cons, List.length_nil, zero_add, ne_eq] <;> decide))

/-- The letter monomials are those of the form `single (ofList [a]) 1`. -/
example : x = single (FreeMonoid.of a) 1 := rfl

/-- The series with value 1 on every word. -/
abbrev ones : FormalSeries ℕ Letter := .ofCoeff fun _ => 1

/-! ### Cauchy product -/

example : (x * y).coeff (ofList [a, b]) = 1 := by series_decide

example : (y * x).coeff (ofList [a, b]) = 0 := by series_decide

/-- The Cauchy product is not commutative on two letters. -/
example : x * y ≠ y * x := fun h => by
  have := congrArg (fun r : FormalSeries ℕ Letter => r.coeff (ofList [a, b])) h
  revert this
  series_decide

/-- `(1 · 1, w)` counts the `|w| + 1` factorizations of `w`, the empty ones included. -/
example : (ones * ones).coeff (ofList [a, b, a]) = 4 := by series_decide

example : (ones * ones).coeff 1 = 1 := by series_decide

example : (x * x).coeff 1 = 0 := by series_decide

example (w : FreeMonoid Letter) : (ones * ones).coeff w = w.toList.length + 1 := by
  rw [coeff_mul_eq_sum]
  simp

/-! ### Noncommutative coefficients -/

private abbrev M := Matrix (Fin 2) (Fin 2) ℕ
private def upper : M := !![0, 1; 0, 0]
private def lower : M := !![0, 0; 1, 0]
private def constSeries (m : M) : FormalSeries M Letter := .ofCoeff fun _ => m

-- At the empty word there is one cut, so these distinguish scalar order independently of words.
example : ((constSeries upper * constSeries lower).coeff 1) 0 0 = 1 := by
  simp [coeff_mul_eq_sum, constSeries, upper, lower]

example : ((hadamard (constSeries lower) (constSeries upper)).coeff 1) 0 0 = 0 := by
  simp [hadamard, constSeries, upper, lower]

-- An unrestricted truncated sum is not the public iteration: the caller must supply properness.
example (r : FormalSeries M Letter) : r.IsProper → FormalSeries M Letter := iteration r

/-! ### The unit -/

example : (1 : FormalSeries ℕ Letter).coeff 1 = 1 := by series_decide

example : (1 : FormalSeries ℕ Letter).coeff (ofList [a]) = 0 := by series_decide

example : (1 : FormalSeries ℕ Letter) = single 1 1 := rfl

example (w : FreeMonoid Letter) :
    (1 : FormalSeries ℕ Letter).coeff w = if w = 1 then 1 else 0 := coeff_one w

/-! ### Proper series and iteration -/

example : (x + y).IsProper := by series_decide

example : ¬ (1 : FormalSeries ℕ Letter).IsProper := by series_decide

example : ¬ ones.IsProper := by series_decide

example : ((x + y) ^ 2).coeff (ofList [a, b]) = 1 := by series_decide

/-- Powers of a proper series vanish on words shorter than the exponent. -/
example : ((x + y) ^ 3).coeff (ofList [a, b]) = 0 :=
  coeff_pow_eq_zero_of_length_lt (by series_decide) (by decide)

/-- Without properness, powers need not vanish on short words. -/
example : (ones ^ 5).coeff (ofList [a]) = 5 := by series_decide

private theorem x_proper : x.IsProper := by series_decide
private theorem add_xy_proper : (x + y).IsProper := by series_decide
private theorem mul_xy_proper : (x * y).IsProper := by series_decide
private theorem add_xx_proper : (x + x).IsProper := by series_decide

example : (iteration x x_proper).coeff (ofList [a, a, a]) = 1 := by series_decide

example : (iteration x x_proper).coeff (ofList [a, b]) = 0 := by series_decide

example : (iteration x x_proper).coeff 1 = 1 := by series_decide

example : (iteration (x + y) add_xy_proper).coeff (ofList [b, a, b]) = 1 := by series_decide

example : (iteration (x * y) mul_xy_proper).coeff (ofList [a, b, a, b]) = 1 := by series_decide

example : (iteration (x * y) mul_xy_proper).coeff (ofList [b, a]) = 0 := by series_decide

/-- `(x + x)^*` counts the `2^n` ways to read `aⁿ`. -/
example : (iteration (x + x) add_xx_proper).coeff (ofList [a, a, a]) = 8 := by series_decide

/-- Summing beyond `|w|` adds nothing. -/
example : (iteration (x + y) add_xy_proper).coeff (ofList [a, b]) =
    ∑ n ∈ Finset.range 7, ((x + y) ^ n).coeff (ofList [a, b]) :=
  coeff_iteration_eq_sum add_xy_proper (by decide)

/-! ### Supports, characteristic series and the Hadamard product -/

/-- The words of length 1. -/
abbrev K : Set (FreeMonoid Letter) := {w | w.toList.length = 1}

/-- The words starting with `a`. -/
abbrev L : Set (FreeMonoid Letter) := {w | w.toList.head? = some a}

example : (charSeries K : FormalSeries ℕ Letter).coeff (ofList [b]) = 1 := by series_decide

example : (charSeries K : FormalSeries ℕ Letter).coeff (ofList [a, b]) = 0 := by series_decide

example :
    (hadamard (charSeries K) (charSeries L) : FormalSeries ℕ Letter).coeff (ofList [a]) = 1 := by
  series_decide

example :
    (hadamard (charSeries K) (charSeries L) : FormalSeries ℕ Letter).coeff (ofList [b]) = 0 := by
  series_decide

example : hadamard (charSeries K : FormalSeries ℕ Letter) (charSeries L) = charSeries (K ∩ L) :=
  hadamard_charSeries K L

example : (charSeries K : FormalSeries ℕ Letter).support = K := support_charSeries K

example : (hadamard (x + y) (x + x)).coeff (ofList [a]) = 2 := by series_decide

/-! ### Monomials -/

/-- A letter monomial `s a`. -/
example : IsMonomial x := isMonomial_single _ _

/-- The empty-word monomial `s ε`. -/
example : IsMonomial (single 1 3 : FormalSeries ℕ Letter) := isMonomial_single _ _

/-- A monomial on a longer word, as in the source's general definition. -/
example : IsMonomial (single (ofList [a, b, b]) 2 : FormalSeries ℕ Letter) :=
  isMonomial_single _ _

example : IsMonomial (0 : FormalSeries ℕ Letter) :=
  (isMonomial_iff _).2 ⟨1, 0, by simp⟩

/-- `x + y` has two words in its support, so it is not a monomial. -/
example : ¬ IsMonomial (x + y) := fun h => by
  have hab := h (show ofList [a] ∈ (x + y).support by series_decide)
    (show ofList [b] ∈ (x + y).support by series_decide)
  revert hab
  decide

end Cslib.Automata.FormalSeries.Test
