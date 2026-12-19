/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledRiskPeakSynchronization
import Mathlib.Tactic

/-! # Worst common decision prior for two overlapping observation bins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan studies comparison of finite laws by tests. The exact shared-prior two-pivot audit of pooling loss is local. -/

namespace PooledRiskPeakSynchronizationTest
open MathlibExt.Probability.PooledRiskPeakSynchronization Finset

-- The ratios (0,2) and (0,4) overlap. Combined loss ties at the two distinct pivots.
-- So the maximizing prior of `worst` need not be unique (not proved as a lemma here).
example :
    let G := fun t : ℝ ↦ loss (fun _ : Fin 2 ↦ 1) ![0,2] t + loss (fun _ ↦ 3) ![0,4] t
    G (1/2) = 2 ∧ G (2/3) = 2 := by norm_num [loss,Fin.sum_univ_succ]

end PooledRiskPeakSynchronizationTest
