/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddDefectRingPatchBills
import Mathlib.Tactic

/-! # Prices of odd-defect ring repairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing sites. The odd-defect repair model and the full location-price profile are derived here. -/

namespace OddDefectRingPatchBillsTest
open MathlibExt.InformationTheory.OddDefectRingPatchBills

example : parity (fun i ↦ decide (i=0 ∨ i=2)) 3 = false := by decide

end OddDefectRingPatchBillsTest
