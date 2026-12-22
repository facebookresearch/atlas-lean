/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NeighborVetoCoinOdds
import Mathlib.Tactic

/-! # Central activity from three marginals on a vetoed path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite sampling, pp. 24–25. Vadhan uses independent sampling. The no-neighbor-success selection experiment and its local inverse are proved here. -/

namespace NeighborVetoCoinOddsTest
open MathlibExt.Probability.NeighborVetoCoinOdds
example : localLaw 1 2 1 = (1/3,1/3,1/3) := by norm_num [localLaw]
end NeighborVetoCoinOddsTest
