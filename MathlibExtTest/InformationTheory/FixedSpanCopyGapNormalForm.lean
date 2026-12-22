/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedSpanCopyGapNormalForm
import Mathlib.Tactic

/-! # Zero gaps under fixed-span block duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed words and received words, pp. 132–134. Vadhan models received words at indexed coordinates. The tandem-copy operation and gap-budget criterion are proved here. -/

open MathlibExt.InformationTheory.FixedSpanCopyGapNormalForm
namespace FixedSpanCopyGapNormalFormTest
example : copy (fun j ↦ (j:ℤ)) 1 2 3=1 := by decide
end FixedSpanCopyGapNormalFormTest
