/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedLeftBlockInterchangeAudit
import Mathlib.Tactic

/-! # Tag-order inversions under adjacent block interchanges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, words indexed by coordinates, pp. 132–134. Vadhan uses indexed codewords. The block-interchange model, recovery theorem and variable-width obstruction are proved here. -/

open MathlibExt.InformationTheory.FixedLeftBlockInterchangeAudit
namespace FixedLeftBlockInterchangeAuditTest
example : audit 3 1 (fun a c ↦ if a=0 ∧ c=2 then (1:ℝ) else 0) 0 2=1 := by
  simp only [audit,Finset.sum_range_succ,Finset.sum_range_zero]; norm_num
end FixedLeftBlockInterchangeAuditTest
