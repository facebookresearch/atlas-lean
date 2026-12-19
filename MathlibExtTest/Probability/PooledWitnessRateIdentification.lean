/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledWitnessRateIdentification
import Mathlib.Tactic

/-! # Relative witness rates from aggregate tagged counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, tagged witnesses for approximate counting, pp. 29–30. Vadhan uses tagged satisfying assignments and selects a first witness. Proportional rate-based ownership and identifiability from aggregate masses are proved here. -/

open MathlibExt.Probability.PooledWitnessRateIdentification
namespace PooledWitnessRateIdentificationTest
-- If every menu contains only the same witness, its rate is irrelevant.
example (v : Unit → ℝ) (h : v () ≠ 0) :
    pooled (fun _ : Unit ↦ {()}) (fun _ ↦ 1) v ()=1 := by simp [pooled,h]
end PooledWitnessRateIdentificationTest
