/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairErrorVoteSeparation
import Mathlib.Tactic

/-! # One-round two-error parity-check correction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for decoding from parity-check expansion and suggests simultaneous threshold flips. The exact two-site overlap criterion is proved here. -/

open MathlibExt.InformationTheory.PairErrorVoteSeparation
namespace PairErrorVoteSeparationTest
-- With private singleton checks, threshold one flips just the two erroneous sites.
example : flips (fun i : Fin 3 ↦ {i}) 0 2 1={0,2} := by decide +kernel
end PairErrorVoteSeparationTest
