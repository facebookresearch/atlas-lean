/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OverlappingParityFaultWidth
import Mathlib.Tactic

/-! # Width of overlapping parity faults

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative distance by coordinate discrepancies. The overlapping sign-fault mechanism and its width calibration are derived here. -/

namespace OverlappingParityFaultWidthTest
open MathlibExt.InformationTheory.OverlappingParityFaultWidth

example : pair (fun _ ↦ 1) 5 (1/2) 0 1 = 1/4 ∧ pair (fun _ ↦ 1) 5 (1/2) 0 2 = 1/16 := by
  norm_num [pair]

end OverlappingParityFaultWidthTest
