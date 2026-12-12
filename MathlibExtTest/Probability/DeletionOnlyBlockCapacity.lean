/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DeletionOnlyBlockCapacity
import Mathlib.Tactic

/-! # Deletion-only feasibility for capped block sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, k-sources, p. 173; §6.3, Definition 6.26, block sources, p. 189. Vadhan bounds conditional atom probabilities in a block source. The two-level criterion for retaining a submeasure without redistribution is proved here. -/

namespace DeletionOnlyBlockCapacityTest
open MathlibExt.Probability.DeletionOnlyBlockCapacity
example : ¬∃ f : Bool → ℝ,(∑ j,f j)=1 ∧
    (∀ j,0 ≤ f j ∧ f j ≤ (if j then 1 else 0) ∧ f j ≤ 1/2) := by
  rintro ⟨f,sum,cap⟩; have a := cap true; have b := cap false
  simp at sum; norm_num at a b; linarith
end DeletionOnlyBlockCapacityTest
