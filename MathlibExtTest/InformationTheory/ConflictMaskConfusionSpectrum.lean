/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConflictMaskConfusionSpectrum
import Mathlib.Tactic

/-! # Conflict-constrained error supports and the confusion budgets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate errors and common received words, pp. 132–134. Vadhan defines adversarial word substitutions. The conflict constraint and component-flip characterization for two transmission budgets are proved here. -/

open MathlibExt.InformationTheory.ConflictMaskConfusionSpectrum
namespace ConflictMaskConfusionSpectrumTest
-- Two conflicting sites cannot both be flipped even when the numerical budget allows two.
example : ¬allowed (fun i j : Bool ↦ i≠j) (fun _ ↦ false) (fun _ ↦ true) 2 := by
  rintro ⟨_,conflict⟩; simpa using conflict true false (by decide)
end ConflictMaskConfusionSpectrumTest
