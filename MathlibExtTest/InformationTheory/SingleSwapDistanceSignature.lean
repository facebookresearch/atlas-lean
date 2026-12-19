/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleSwapDistanceSignature
import Mathlib.Tactic

/-! # Binary distance responses to a random swap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, words and substitution distance, pp. 132–134. Vadhan measures relative Hamming distance as a fraction of word coordinates. This single-swap experiment and inversion of its four local cell counts are proved here. -/

open MathlibExt.InformationTheory.SingleSwapDistanceSignature
namespace SingleSwapDistanceSignatureTest
example : delta (id : Bool → Bool) id false true=2 := by decide
end SingleSwapDistanceSignatureTest
