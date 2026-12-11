/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWeightCommonReportCounts
import Mathlib.Tactic

/-! # Common binary reports with a prescribed weight

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses ordinary Hamming balls on unrestricted received words. The four-cell count and constrained intersection here use closed integer budgets and a fixed-weight output. -/

open MathlibExt.InformationTheory.FixedWeightCommonReportCounts Finset
namespace FixedWeightCommonReportCountsTest
-- On three positions, the parents 110 and 011 have only the middle singleton within
-- one substitution of each. Dropping the weight constraint would also allow 111.
private def x (i : Fin 3) := decide (i ≠ 2)
private def y (i : Fin 3) := decide (i ≠ 0)
example : #{S : Finset (Fin 3) | S.card=1 ∧ #{i | x i ≠ decide (i ∈ S)} ≤ 1 ∧
    #{i | y i ≠ decide (i ∈ S)} ≤ 1} = 1 := by decide +kernel
example : (cell x y univ (true,true)).card=1 := by decide +kernel
end FixedWeightCommonReportCountsTest
