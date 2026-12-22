/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MinimalSwitchQuotaHistograms
import Mathlib.Tactic

/-! # Minimal-switch donor quota histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, p. 163. Vadhan allows either secret to determine a reply. The normalized quota histogram at the minimum switch count and its gap inverse are derived here. -/

namespace MinimalSwitchQuotaHistogramsTest
open MathlibExt.InformationTheory.MinimalSwitchQuotaHistograms

example : histogram 1 [2,3]=histogram 1 [3,2] := by simp [histogram,mul_comm]

end MinimalSwitchQuotaHistogramsTest
