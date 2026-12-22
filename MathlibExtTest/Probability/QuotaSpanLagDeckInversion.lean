/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QuotaSpanLagDeckInversion
import Mathlib.Tactic

/-! # Sample spans resolved by rank separation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite numerical observations, pp. 24–25. Vadhan describes sampling numerical observations. The without-replacement range histograms and rank-lag ambiguity are proved here. -/

open MathlibExt.Probability.QuotaSpanLagDeckInversion
namespace QuotaSpanLagDeckInversionTest
example : deck (fun i ↦ 2*i) 4 1 4=2 := by decide
end QuotaSpanLagDeckInversionTest
