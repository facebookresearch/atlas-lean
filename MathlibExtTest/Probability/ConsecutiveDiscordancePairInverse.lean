/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConsecutiveDiscordancePairInverse
import Mathlib.Tactic

/-! # Conditioned orientations of two successive unequal pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition matrices, pp. 35–37; §6.1.1, independent bits, p. 170. Vadhan distinguishes independent bits from dependent sources and defines finite walk kernels. The four-bit retained orientation table and its inverse are proved here. -/

namespace ConsecutiveDiscordancePairInverseTest
open MathlibExt.Probability.ConsecutiveDiscordancePairInverse
example : table (1/2) (1/4) false true = 3/16 := by norm_num [table]
end ConsecutiveDiscordancePairInverseTest
