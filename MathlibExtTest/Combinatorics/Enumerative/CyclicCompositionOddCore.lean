/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CyclicCompositionOddCore
import Mathlib.Tactic.NormNum

/-! Tests for the cyclic composition defect: parity, periodic orbits, and powers of two. -/

namespace MathlibExtTest.Combinatorics.Enumerative.CyclicCompositionOddCore

open MetaMathlibExt

private abbrev oddParts := setMultiplicity {a | Odd a}

-- Four odd-part necklaces of size six: 1^6, 3+1+1+1, 3+3 and 5+1. The first and third
-- have nontrivial rotational symmetry. With size three, three choices of color on the part
-- 3, two choices on the part 2 in 2+1, and 1+1+1 give six colored necklaces.
example : cyclicCompositionCountMod oddParts 1 0 6 = 4 ∧
    cyclicCompositionCountMod id 1 0 3 = 6 ∧ cyclicCompositionCountMod oddParts 1 0 3 = 2 := by
  decide +kernel

-- On even totals the parity correction is essential: the uncorrected Lucas average is five,
-- not the four odd-part necklaces of size six.
example : (1 / 6 : ℚ) * (∑ k ∈ (6 : ℕ).divisors, (k.totient : ℚ) * lucasNumber (6 / k)) = 5 ∧
    (6 : ℚ) * cyclicCompositionCountMod oddParts 1 0 6 = 24 := by
  constructor
  · decide +kernel
  · have h := cyclicOddComposition_mul_eq_lucas_sum (by decide : 0 < 6)
    exact_mod_cast h.trans (by decide +kernel : _ = (24 : ℚ))

-- A repeated doubling must not change the defect; 40 has odd core five.
example : (2 * cyclicCompositionCountMod oddParts 1 0 80 - cyclicCompositionCountMod id 1 0 40 : ℤ)
    = 3 := by
  have h := (cyclicCompositionCount_dual_defect_eq (n := 40) (by decide)).1
  rw [show 40 / 2 ^ (40 : ℕ).factorization 2 = 5 by decide +kernel] at h
  exact h.trans (by decide +kernel)

-- For an odd prime power, the divisor average counts periodic boundary patterns as well.
example : cyclicCompositionCountMod oddParts 1 0 9 = 10 := by
  have h := cyclicOddComposition_eq_lucas_average (u := 9) (by decide)
  exact_mod_cast (h.trans (by decide +kernel : _ = (10 : ℚ)))

-- All powers of two have odd core one, including size one itself.
example (a : ℕ) :
    (2 * cyclicCompositionCountMod oddParts 1 0 (2 * 2 ^ a) -
      cyclicCompositionCountMod id 1 0 (2 ^ a) : ℤ) = 1 := by
  have h := (cyclicCompositionCount_dual_defect_eq (n := 2 ^ a) (by positivity)).1
  have fac : (2 ^ a : ℕ).factorization 2 = a := by
    simp [Nat.factorization_pow, Nat.Prime.factorization_self Nat.prime_two]
  rw [fac, Nat.div_self (by positivity)] at h
  exact h.trans (by decide)

end MathlibExtTest.Combinatorics.Enumerative.CyclicCompositionOddCore
