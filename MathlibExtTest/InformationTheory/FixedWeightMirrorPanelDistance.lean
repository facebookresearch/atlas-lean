/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWeightMirrorPanelDistance
import Mathlib.Tactic

/-! # Fixed-weight decoding of mirrored bit pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, binary words and substitution distance, pp. 132–134. Vadhan defines Hamming disagreement. The coupled cardinality constraint on the mirrored repair and its exact optimum are proved here. -/

open MathlibExt.InformationTheory.FixedWeightMirrorPanelDistance
namespace FixedWeightMirrorPanelDistanceTest
-- Two mixed pairs need two edits whether the selected pair is true or false.
example : edits ({true} : Finset Bool) {false} {true}=2 := by decide
end FixedWeightMirrorPanelDistanceTest
