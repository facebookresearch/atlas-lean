/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConstantIntervalOverwriteReports
import Mathlib.Tactic

/-! # Constant-symbol interval overwrite observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan models substitution distance between aligned words. The channel here overwrites one whole interval with a constant and counts reports, not edit scripts or arbitrary substitutions in a window. -/

open MathlibExt.InformationTheory.ConstantIntervalOverwriteReports
namespace ConstantIntervalOverwriteReportsTest
-- The first position of 010 already equals the paint bit. Painting zero through
-- positions 0 and 1 gives exactly the same report as painting only position 1.
private def w (i : Fin 3) := i==1
example : paint w false 0 1=paint w false 1 1 ∧ paint w false 1 1 ≠ w := by decide +kernel
end ConstantIntervalOverwriteReportsTest
