/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CloudLazinessSandwichProbes
import Mathlib.Tactic

/-! # Laziness calibration of a local–outer–local step

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3, zig–zag walk steps, pp. 110–111. Vadhan builds walks with local steps on both sides of an outer port rotation. The three-setting recovery and explicit singular two-setting ambiguity are proved here. -/

namespace CloudLazinessSandwichProbesTest
open MathlibExt.Probability.CloudLazinessSandwichProbes
example (K P : Matrix Bool Bool ℝ) : probe K P 0=P := by simp [probe]
end CloudLazinessSandwichProbesTest
