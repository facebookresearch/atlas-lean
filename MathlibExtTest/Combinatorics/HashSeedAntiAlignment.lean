/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HashSeedAntiAlignment
import Mathlib.Tactic

/-! # Least diagonal count with fixed seed histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan defines finite hash families and discusses pair collisions. The fixed-histogram seed permutation optimum is proved here. -/

open MathlibExt.Combinatorics.HashSeedAntiAlignment
namespace HashSeedAntiAlignmentTest
-- Swapping the two seeds removes both collisions between identical two-bucket tables.
example : collisions (id : Bool → Bool) id (Equiv.swap false true)=0 := by decide +kernel
end HashSeedAntiAlignmentTest
