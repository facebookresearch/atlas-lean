/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LyingThresholdIntervalPacking
import Mathlib.Tactic

/-! # Error-robust threshold separation on a line

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, question oracles, p. 163. Vadhan asks about questions answered from either of two secrets. The single hidden threshold, bounded corruptions and sharp interval design are derived here. -/

namespace LyingThresholdIntervalPackingTest
open MathlibExt.InformationTheory.LyingThresholdIntervalPacking

example : secure 1 (fun _ ↦ 1) (2,4) ∧ ¬secure 1 (fun _ ↦ 1) (2,3) := by
  norm_num [secure,Finset.sum_const]
  exact ⟨1,le_rfl,by decide⟩

end LyingThresholdIntervalPackingTest
