/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedThresholdPanelRepair
import Mathlib.Tactic

/-! # Minimum panel edits for two tail-count gains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, bounded oracle scores, p. 24; §3.5.4, Definition 3.29, p. 71. Vadhan studies bounded oracle scores and deviation thresholds. The two-threshold upgrade protocol and its sharp joint cost are proved here. -/

open MathlibExt.Probability.PairedThresholdPanelRepair
namespace PairedThresholdPanelRepairTest
-- The same individual upgrade can cross both a low and a high threshold.
example : eligible (Finset.univ : Finset Bool) (fun _ ↦ 0) (fun i ↦ if i then 4 else 1) 3={true} := by decide
end PairedThresholdPanelRepairTest
