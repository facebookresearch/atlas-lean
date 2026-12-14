/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CompositionDecoderScale
import Mathlib.Tactic

/-! # Ordinal calibration from constant-composition decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines the fractional Hamming distance. The inference of a common cost scale from constant-composition block rankings is local. -/

namespace CompositionDecoderScaleTest

private def directed (i j : Fin 3) : ℤ := if i = j then 0 else if i + 1 = j then 3 else 1
private def discrete (i j : Fin 3) : ℤ := if i = j then 0 else 1
private def circuit : List ((Fin 3 × Fin 3) × Fin 3) := [((2,1),0), ((0,2),1), ((1,0),2)]

-- Every symmetrized substitution cost has the same scale. The two rotations
-- use the same three letters, but their costs no longer tie at the received word.
example : (∀ i j, directed i j + directed j i = 4 * discrete i j) ∧
    (circuit.map (fun z ↦ z.1.1)).Perm (circuit.map (fun z ↦ z.1.2)) ∧
    (circuit.map (fun z ↦ directed z.1.1 z.2 - directed z.1.2 z.2)).sum = 6 ∧
    (circuit.map (fun z ↦ discrete z.1.1 z.2 - discrete z.1.2 z.2)).sum = 0 := by
  decide

end CompositionDecoderScaleTest
