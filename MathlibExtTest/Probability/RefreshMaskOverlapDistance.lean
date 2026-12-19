/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RefreshMaskOverlapDistance
import Mathlib.Tactic

/-! # Unrefreshed mask overlaps in product walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. Vadhan treats simultaneous product steps. This overlap identity is for arbitrary exogenously chosen refresh schedules and nonuniform product targets, not a spectral decomposition of a particular scan kernel. -/

open MathlibExt.Probability.RefreshMaskOverlapDistance Finset
namespace RefreshMaskOverlapDistanceTest
-- Freezing a symbol with reference probability 1/4 gives likelihood four at that
-- symbol and zero elsewhere. A refreshed coordinate has likelihood one even there.
private noncomputable def p (_ : Unit) (b : Bool) : ℝ := if b then 1/4 else 3/4
example : factor p (fun _ ↦ true) univ () true=4 ∧ factor p (fun _ ↦ true) ∅ () false=1 := by
  norm_num [factor,p]
end RefreshMaskOverlapDistanceTest
