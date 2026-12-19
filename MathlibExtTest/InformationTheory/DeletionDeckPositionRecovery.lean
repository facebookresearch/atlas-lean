/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DeletionDeckPositionRecovery
import Mathlib.Tactic

/-! # Positional reconstruction from a one-deletion deck

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan models aligned words under substitutions. The complete deletion deck here is a different observation channel and is not a single deletion trace. -/

open MathlibExt.InformationTheory.DeletionDeckPositionRecovery
namespace DeletionDeckPositionRecoveryTest
-- Length two really does lose the orientation of a single one. At length three,
-- moving that one from the first to the second position changes the first column sum.
private def leftBit (i : ℕ) : Bool := i==0
private def rightBit (i : ℕ) : Bool := i==1
example : column leftBit 2 0=column rightBit 2 0 ∧ column leftBit 3 0 ≠ column rightBit 3 0 := by
  decide +kernel
end DeletionDeckPositionRecoveryTest
