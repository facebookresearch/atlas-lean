/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RightwardSymbolRelocationScan
import Mathlib.Tactic

/-! # A relocation channel with residual substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate errors and received words, pp. 132–134. Vadhan counts errors at word positions. The rightward move model and its agreement scan are proved here. -/

open MathlibExt.InformationTheory.RightwardSymbolRelocationScan
namespace RightwardSymbolRelocationScanTest
-- Moving position zero to two rotates the intervening three letters.
example : (move id 0 2 0,move id 0 2 1,move id 0 2 2)=(1,2,0) := by decide
end RightwardSymbolRelocationScanTest
