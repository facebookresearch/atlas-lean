/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StickyRunConfusionVolume
import Mathlib.Tactic

/-! # Common received lengths under symbol duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines aligned words, Hamming distance and decoding. This channel duplicates symbols within a fixed run pattern; its duplication-budget criterion is proved here, and the common-report count is the classical stars-and-bars count. -/

open MathlibExt.InformationTheory.StickyRunConfusionVolume
namespace StickyRunConfusionVolumeTest
-- Runs (1,3) and (2,2) require common length vector (2,3) before any extra copies.
private def x (b : Bool) := if b then 1 else 3
private def y (_ : Bool) := 2
example : floorRun x y true=2 ∧ floorRun x y false=3 := by decide +kernel
end StickyRunConfusionVolumeTest
