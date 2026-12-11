/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FreeCoordinateImageDistance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Linear output distance on a partially fixed source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, oblivious bit-fixing example, p. 173. Vadhan gives a bit-fixing source as an example of min-entropy. The finite abelian-group result calculates the output loss rather than assuming a uniform output or reconstructing the input. -/

open MathlibExt.Probability.FreeCoordinateImageDistance
namespace FreeCoordinateImageDistanceTest
-- A fixed coordinate supplies the offset for the zero map. Both seeds reach that one
-- symbol, and varying the offset produces disjoint output supports.
example : copies (0 : ZMod 2 →+ ZMod 2) 1 1=2 ∧ copies (0 : ZMod 2 →+ ZMod 2) 1 0=0 := by
  decide +kernel
end FreeCoordinateImageDistanceTest
