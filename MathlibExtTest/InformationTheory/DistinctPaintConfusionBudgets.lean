/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DistinctPaintConfusionBudgets
import Mathlib.Tactic

/-! # Confusion under distinct fixed overwrite symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, substitutions and decoding ambiguity, pp. 132–134. Vadhan defines ordinary Hamming corruption and unique decoding. The two fixed-symbol channels and their separate-budget confusion test are proved here. -/

open MathlibExt.InformationTheory.DistinctPaintConfusionBudgets
namespace DistinctPaintConfusionBudgetsTest
-- Painting a single zero bit true needs exactly one effective write.
example : fits true 1 (fun _ : Unit ↦ false) (fun _ ↦ true) ∧
    ¬fits true 0 (fun _ : Unit ↦ false) (fun _ ↦ true) := by simp [fits]
end DistinctPaintConfusionBudgetsTest
