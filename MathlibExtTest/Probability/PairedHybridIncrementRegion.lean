/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedHybridIncrementRegion
import Mathlib.Tactic

/-! # Two prescribed coordinates of a hybrid difference profile

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3, telescoping hybrids, p. 226. Vadhan telescopes adjacent hybrid differences. The two-coordinate feasibility region with a local variation cap is proved here. -/

namespace PairedHybridIncrementRegionTest
open MathlibExt.Probability.PairedHybridIncrementRegion

example : smooth (fun x : ℝ ↦ x) (fun x ↦ 2*x-1) 2 := by
  intro x y; have h := le_abs_self (x-y); linarith

end PairedHybridIncrementRegionTest
