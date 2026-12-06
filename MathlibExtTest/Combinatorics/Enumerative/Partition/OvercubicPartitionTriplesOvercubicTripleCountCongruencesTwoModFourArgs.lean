/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs

/-!
# Tests for overcubic partition triple congruences

Each of the eight congruences is applied at `n = 1` and `α = 1`.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility Properties for
  Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 4, eqs. (9)-(15) and (17).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs

open MetaMathlibExt

example : (16 : ℤ) ∣ overcubicTripleCount 30 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).1

example : (16 : ℤ) ∣ overcubicTripleCount 26 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.1

example : (8 : ℤ) ∣ overcubicTripleCount 210 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 258 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 1890 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 2322 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 153090 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.2.2.1

example : overcubicTripleCount 738 ≡ overcubicTripleCount 82 [ZMOD 8] := by
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.2.2.2

end MathlibExtTest.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs
