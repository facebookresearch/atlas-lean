/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SynchronizedSupportMixingHorizon
import Mathlib.Tactic

/-! # Synchronized meeting support and common row mass

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions and powers, pp. 35–37; §4.2, finite walk mixing, pp. 92–93. Vadhan studies finite walks using their transition matrices. This support-only finite deadline and quantitative overlap certificate are proved here. -/

open MathlibExt.Probability.SynchronizedSupportMixingHorizon
namespace SynchronizedSupportMixingHorizonTest
-- A positive transition to the same third state is a one-step meeting.
example : meet (fun _ _ : Bool ↦ (1/2:ℝ)) 1 true false := by
  right; exact ⟨false,false,by norm_num,by norm_num,rfl⟩
end SynchronizedSupportMixingHorizonTest
