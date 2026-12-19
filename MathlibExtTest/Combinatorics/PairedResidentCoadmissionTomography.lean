/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedResidentCoadmissionTomography
import Mathlib.Tactic

/-! # Hidden simultaneous writes in paired resident slots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan describes dictionary writes and hash collisions. The paired-slot admission scheme and identification from stationary residents are proved here. -/

open MathlibExt.Combinatorics.PairedResidentCoadmissionTomography
namespace PairedResidentCoadmissionTomographyTest
-- Both slots always install the sole key when all opportunities are joint writes.
example : balance (fun _ : Unit ↦ 1) (fun _ ↦ 1) 1 1 (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  intro i j; cases i; cases j; norm_num
end PairedResidentCoadmissionTomographyTest
