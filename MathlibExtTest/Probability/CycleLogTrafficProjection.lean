/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CycleLogTrafficProjection
import Mathlib.Tactic

/-! # Log-ratio correction on a walk cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, directed and undirected walks, pp. 35–37. Vadhan describes finite random walks. The weighted least-square correction of cycle log ratios is proved here. -/

open MathlibExt.Probability.CycleLogTrafficProjection
namespace CycleLogTrafficProjectionTest
-- Opposite unit log discrepancies give energy two at the constant potential.
example : energy 2 (fun i ↦ if i=0 then 1 else -1) (fun _ ↦ 1) (fun _ ↦ 0)=2 := by
  norm_num [energy,Finset.sum_range_succ]
end CycleLogTrafficProjectionTest
