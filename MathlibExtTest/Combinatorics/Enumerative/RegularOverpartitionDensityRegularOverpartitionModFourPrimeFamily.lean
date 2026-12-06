/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDensityRegularOverpartitionModFourPrimeFamily
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for the prime-family congruence

The examples use repeated and distinct primes at positive `n`, regularity parameters
that divide or do not divide the argument, and a composite regularity parameter.
A corollary covers the entire progression `324 * n + 189` for `ℓ = 3`.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 5.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace RegularOverpartitionDensityRegularOverpartitionModFourPrimeFamily

open MetaMathlibExt

example : Nat.ModEq 4 (regularOverpartitionCount 3 513) 0 := by
  simpa [Fin.prod_univ_one] using
    regularOverpartition_mod_four_prime_family 3 1 1 1 (by decide)
      (fun _ => 3) (by intro i; decide) (by decide)

example : Nat.ModEq 4 (regularOverpartitionCount 7 513) 0 := by
  simpa [Fin.prod_univ_one] using
    regularOverpartition_mod_four_prime_family 7 1 1 1 (by decide)
      (fun _ => 3) (by intro i; decide) (by decide)

example : Nat.ModEq 4 (regularOverpartitionCount 7 2709) 0 := by
  simpa [Fin.prod_univ_one] using
    regularOverpartition_mod_four_prime_family 7 1 1 2 (by decide)
      ![3, 7] (by intro i; fin_cases i <;> decide) (by decide)

example : Nat.ModEq 4 (regularOverpartitionCount 15 945) 0 := by
  simpa [Fin.prod_univ_one] using
    regularOverpartition_mod_four_prime_family 15 1 1 5 (by decide)
      (fun _ => 3) (by intro i; decide) (by decide)

example (n : ℕ) : Nat.ModEq 4 (regularOverpartitionCount 3 (324 * n + 189)) 0 := by
  have h := regularOverpartition_mod_four_prime_family 3 n 1 1 (by decide)
    (fun _ => 3) (by intro i; decide) (by decide)
  rw [Fin.prod_univ_one] at h
  have he : 3 ^ 2 * 3 * (3 * (4 * n + 1) + 4 * 1) = 324 * n + 189 := by ring
  simpa only [he] using h

end RegularOverpartitionDensityRegularOverpartitionModFourPrimeFamily
end MathlibExtTest.Combinatorics.Enumerative
