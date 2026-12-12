/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlternatingTripleAffineAddresses
import Mathlib.Tactic

/-! # Alternating triple address words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23, p. 65. Vadhan constructs hash functions from affine maps over a field. The alternating-composition observations and their singular fibers are derived here. -/

namespace AlternatingTripleAffineAddressesTest
open MathlibExt.Combinatorics.AlternatingTripleAffineAddresses

example : triples (2:ℚ) 1 3 4 2 = (39,67) := by norm_num [triples]

end AlternatingTripleAffineAddressesTest
