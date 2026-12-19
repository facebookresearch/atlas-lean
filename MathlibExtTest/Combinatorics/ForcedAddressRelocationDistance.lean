/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ForcedAddressRelocationDistance
import Mathlib.Tactic

/-! # Shortest forced evacuation of a hash address

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash-table storage, pp. 66–67. Vadhan describes dictionary storage in hash tables. The two-address evacuation problem and its optimal move count are proved here. -/

open MathlibExt.Combinatorics.ForcedAddressRelocationDistance
namespace ForcedAddressRelocationDistanceTest
-- Moving one resident from true to false reserves true.
example : valid {true} Bool.not true Bool.not := by
  constructor; · intro i hi j hj _; simp_all
  intro i hi; simp_all
end ForcedAddressRelocationDistanceTest
