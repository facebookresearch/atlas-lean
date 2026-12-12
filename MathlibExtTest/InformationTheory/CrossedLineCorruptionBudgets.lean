/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossedLineCorruptionBudgets
import Mathlib.Tactic

/-! # Row and column error budgets for competing arrays

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate disagreements and decoding, pp. 132–134. Vadhan considers worst-case symbol errors. The different line budgets and nested-neighborhood optimum for matrix-shaped words are proved here. -/

open MathlibExt.InformationTheory.CrossedLineCorruptionBudgets
namespace CrossedLineCorruptionBudgetsTest
-- The false row of this disagreement array has just one exceptional column.
example : neighborhood (fun _ _ : Bool ↦ false) (fun i j ↦ i || j) false={true} := by decide
end CrossedLineCorruptionBudgetsTest
