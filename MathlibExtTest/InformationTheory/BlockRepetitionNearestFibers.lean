/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockRepetitionNearestFibers
import Mathlib.Tactic

/-! # Nearest messages for block repetition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines Hamming distance and decoding. The variable-block nearest-message and covering formulas are proved here. -/

open MathlibExt.InformationTheory.BlockRepetitionNearestFibers
namespace BlockRepetitionNearestFibersTest
-- A two-position repetition with one received one is tied for both possible message bits.
example : cost (fun _ : Unit ↦ 2) (fun _ ↦ {0}) (fun _ ↦ true)=1 ∧
    cost (fun _ : Unit ↦ 2) (fun _ ↦ {0}) (fun _ ↦ false)=1 := by decide +kernel
end BlockRepetitionNearestFibersTest
