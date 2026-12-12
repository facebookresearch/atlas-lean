/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversibleLabelMemoryDefect
import Mathlib.Tactic

/-! # Three-time memory defect of reversible labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition rows, pp. 35–36. Vadhan describes the transition matrix of a finite graph walk. This three-time partition diagnostic is proved here. -/

open MathlibExt.Probability.ReversibleLabelMemoryDefect
namespace ReversibleLabelMemoryDefectTest
-- A deterministic two-state flip goes to the opposite label with unit mass.
private def P (i j : Bool) : ℝ := if i=j then 0 else 1
example : toLabel P id true false=1 ∧ toLabel P id true true=0 := by
  norm_num [toLabel,P,Fintype.sum_bool]
end ReversibleLabelMemoryDefectTest
