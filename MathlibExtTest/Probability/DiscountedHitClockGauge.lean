/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscountedHitClockGauge
import Mathlib.Tactic

/-! # Discounted first hits and an unidentified clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks and hitting times, pp. 35–37. Vadhan uses finite transition tables to analyze hitting times. This inverse from target-stopped discounted readings is derived here. -/

namespace DiscountedHitClockGaugeTest
open MathlibExt.Probability.DiscountedHitClockGauge
example : fits (1 : Matrix Bool Bool ℝ) 1 (1/2) := by
  refine ⟨fun j ↦ by simp,?_⟩
  intro i j ne; simp [ne]
end DiscountedHitClockGaugeTest
