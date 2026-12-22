/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneFewerRunTestLoss
import Mathlib.Tactic

/-! # Sharp cost of one fewer interval in an ordered event test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, variation as an event test, p. 169. Vadhan takes a supremum over unrestricted events. The one-fewer-run price for alternating signed masses is proved here. -/

namespace OneFewerRunTestLossTest
open MathlibExt.Probability.OneFewerRunTestLoss
example : runs (Finset.univ : Finset (Fin 3)) ({0} : Finset (Fin 2)) = 2 := by
  norm_num [runs]
end OneFewerRunTestLossTest
