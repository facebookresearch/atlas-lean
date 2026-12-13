/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrimitiveDonorGapCorrelations
import Mathlib.Tactic

/-! # Primitive gaps between informative two-secret questions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two-secret oracle, p. 163. Vadhan asks about an oracle that can use either secret. The noisy switching donor, hidden primitive clock and correlation inverse are derived here. -/

namespace PrimitiveDonorGapCorrelationsTest
open MathlibExt.InformationTheory.PrimitiveDonorGapCorrelations

example : report (1/2) (1/4) 4=report (1/16) (1/2) 5 := by norm_num [report]

end PrimitiveDonorGapCorrelationsTest
