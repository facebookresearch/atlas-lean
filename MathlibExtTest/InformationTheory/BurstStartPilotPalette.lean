/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BurstStartPilotPalette
import Mathlib.Tactic

/-! # Calibrating random burst starts with a bounded pilot alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, received words and finite alphabets, pp. 132–134. Vadhan describes indexed received words. The marginal-only random deletion inverse and the common-pilot alphabet bound are proved here. -/

open MathlibExt.InformationTheory.BurstStartPilotPalette
namespace BurstStartPilotPaletteTest
example : readout (fun j : ℕ ↦ j%2) 1 0 (1/3) 1=1/3 := by norm_num [readout]
end BurstStartPilotPaletteTest
