/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedFourDonorAxisParity

/-! # Pair projections of balanced binary donor words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures relative Hamming distance via disagreement at a coordinate. The four-donor balanced projection model and orbit classification are derived here. -/

namespace BalancedFourDonorAxisParityTest
open MathlibExt.InformationTheory.BalancedFourDonorAxisParity

example : pairCount 0 1 false true=2 ∧ pairCount 1 1 true false=4 := by decide

end BalancedFourDonorAxisParityTest
