/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoModTwentyFour

/-!
# Tests for the triple-partition congruence modulo 24

Both choices of `N` are exercised with `t = 5` and `n = 1`. The positive parameter
is coprime to six, and the resulting partition indices are 112 and 187.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 1,
  Equation (4).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoModTwentyFour

example : Nat.ModEq 24 (MetaMathlibExt.tripleRegularPartitionCount 2 112) 0 :=
  MetaMathlibExt.tripleTwo_mod_twentyFour 5 1 33 (by decide) (by decide) (Or.inl rfl)

example : Nat.ModEq 24 (MetaMathlibExt.tripleRegularPartitionCount 2 187) 0 :=
  MetaMathlibExt.tripleTwo_mod_twentyFour 5 1 57 (by decide) (by decide) (Or.inr rfl)

end MathlibExtTest.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoModTwentyFour
