/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NoisyCohortAffineAddresses
import Mathlib.Tactic

/-! # Unseen affine addresses behind noisy cohort moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5, Construction 3.23, p. 65. Vadhan constructs affine hash addresses over finite fields. This real-valued cohort mixture and its unknown noise floor are derived here. -/

namespace NoisyCohortAffineAddressesTest
open MathlibExt.Combinatorics.NoisyCohortAffineAddresses

example : variance 1 0 1 2 3 1 (3/2)=47/4 := by norm_num [variance]

end NoisyCohortAffineAddressesTest
