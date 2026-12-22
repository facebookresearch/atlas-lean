/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedComparisonPanelRisk
import Mathlib.Tactic

/-! # Comparison panels with balanced replication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, variance of sums, pp. 68–69; §2.3.1, sampling finite scores, p. 24. Vadhan analyzes means and expands second moments. The comparison covariance model and the optimal joint design are proved here. -/

open MathlibExt.Probability.BalancedComparisonPanelRisk
namespace BalancedComparisonPanelRiskTest
-- In the diagonal two-by-two panel every row has one comparison.
example (i : Bool) : deg (fun a b : Bool ↦ decide (a=b)) i=1 := by cases i <;> decide +kernel
end BalancedComparisonPanelRiskTest
