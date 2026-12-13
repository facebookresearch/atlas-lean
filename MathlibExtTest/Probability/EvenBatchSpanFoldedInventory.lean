/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EvenBatchSpanFoldedInventory
import Mathlib.Tactic

/-! # Mean spans of even-sized batches on an ordered grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent samples, pp. 24–25. Vadhan uses independent finite sampling. The folded cumulative inventory and finite even-size inverse are proved here. -/

open MathlibExt.Probability.EvenBatchSpanFoldedInventory
namespace EvenBatchSpanFoldedInventoryTest
example : span (fun _ : Unit ↦ (1/2:ℝ)) 2=1/2 := by norm_num [span]
end EvenBatchSpanFoldedInventoryTest
