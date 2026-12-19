/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EdgeParityReadoutRadius
import Mathlib.Tactic

/-! # Recovery from erased and corrupted edge parities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, pp. 31–32; §5.1, substitution errors and decoding ambiguity, pp. 132–134. Vadhan defines cuts and relates ordinary substitution ambiguity to distance. The parity-report criterion with fixed erased labels is proved here. -/

open MathlibExt.InformationTheory.EdgeParityReadoutRadius
namespace EdgeParityReadoutRadiusTest
-- A loop reads zero; a true-to-false edge reads one.
example : parity (fun _ : Unit ↦ true) (fun _ ↦ true) id ()=false ∧
    parity (fun _ : Unit ↦ true) (fun _ ↦ false) id ()=true := by decide
end EdgeParityReadoutRadiusTest
