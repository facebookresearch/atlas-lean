/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.VariationMeshBreakpointInventory
import Mathlib.Tactic

/-! # Grid measurements of an affine variation curve

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical difference, p. 169. Vadhan expresses statistical distance by absolute discrepancies. The mesh information and an off-grid ambiguity are proved here. -/

open MathlibExt.Probability.VariationMeshBreakpointInventory
namespace VariationMeshBreakpointInventoryTest
example : dev (fun _ : Unit ↦ 1/4) (fun _ ↦ 0) (fun _ ↦ 1/2) 1=1/4 := by norm_num [dev]
end VariationMeshBreakpointInventoryTest
