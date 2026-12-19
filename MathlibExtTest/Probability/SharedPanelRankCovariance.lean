/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedPanelRankCovariance
import Mathlib.Tactic

/-! # Covariance of ranks against overlapping reference panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, oracle samples, p. 24; §3.5.4, variance and independence in sampling, pp. 68–69. Vadhan analyzes independent oracle samples and pairwise cancellations. The two-target panel-rank design and its overlap inverse are proved here. -/

open MathlibExt.Probability.SharedPanelRankCovariance
namespace SharedPanelRankCovarianceTest
-- A tie does not count as a strict win.
example (a : ℕ) : rank ({0} : Finset ℕ) (fun x y : ℕ ↦ if y<x then 1 else 0)
    (fun _ ↦ a) a = 0 := by simp [rank]
end SharedPanelRankCovarianceTest
