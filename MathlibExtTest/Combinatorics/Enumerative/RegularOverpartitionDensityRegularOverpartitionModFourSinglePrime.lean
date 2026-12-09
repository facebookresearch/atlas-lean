/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDensityRegularOverpartitionModFourSinglePrime

/-!
# Tests for the single-prime overpartition congruence

Concrete instances use the primes three and five, positive progression parameters, and
regularity parameters that do and do not divide the argument.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Corollary 1.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace RegularOverpartitionDensityRegularOverpartitionModFourSinglePrime

open MetaMathlibExt

example : Nat.ModEq 4 (regularOverpartitionCount 3 513) 0 := by
  simpa using regularOverpartition_mod_four_single_prime 3 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Nat.ModEq 4 (regularOverpartitionCount 7 513) 0 := by
  simpa using regularOverpartition_mod_four_single_prime 7 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Nat.ModEq 4 (regularOverpartitionCount 3 4125) 0 := by
  simpa using regularOverpartition_mod_four_single_prime 3 5 1 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Nat.ModEq 4 (regularOverpartitionCount 3 6125) 0 := by
  simpa using regularOverpartition_mod_four_single_prime 3 5 1 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide)

end RegularOverpartitionDensityRegularOverpartitionModFourSinglePrime
end MathlibExtTest.Combinatorics.Enumerative
