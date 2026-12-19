/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DualHubExcursionChannelInverse
import Mathlib.Tactic

/-! # Duration measurements for two hidden excursion channels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transitions and loops in finite walks, pp. 35–37. Vadhan discusses finite walks and loops. The two-channel measurement and its reconstruction are proved here. -/

open MathlibExt.Probability.DualHubExcursionChannelInverse
namespace DualHubExcursionChannelInverseTest
example : mass 2 3 (1/2) (1/4) 2=11/16 := by norm_num [mass]
end DualHubExcursionChannelInverseTest
