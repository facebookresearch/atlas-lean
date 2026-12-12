/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OppositePairCutDispersion
import Mathlib.Tactic

/-! # Cut values from independent opposite-pair orientations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, p. 31. Vadhan outputs a uniformly random vertex subset as a cut. The constrained balanced coloring and its dispersion criterion are proved here. -/

open MathlibExt.Combinatorics.OppositePairCutDispersion
namespace OppositePairCutDispersionTest
-- With one paired block, its internal weight is always cut and there are no cross-block edges.
example (x : BooleanCube.BoolCube 0) : score 4 (fun _ ↦ 0) (fun _ ↦ 0) x=4 := by
  simp [score]
end OppositePairCutDispersionTest
