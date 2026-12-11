/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LayeredWeightedMinhash
import Mathlib.Tactic

/-! # Minimum-rank sketches of integer-weighted sets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. Vadhan defines pairwise-independent random functions and asks about collision agreement as a code parameter. Neither source passage gives this weighted minimum-rank law. -/

open MathlibExt.Probability.LayeredWeightedMinhash Finset
namespace LayeredWeightedMinhashTest
-- For one key with respective weights one and two, only the first of the two layers is
-- common. If the second layer is ranked first, the projected keys agree but the tags do not.
private def s : Finset (Fin 2) := {0}
private def t : Finset (Fin 2) := univ
example : pick (Equiv.swap 0 1) s (by decide) = 0 ∧ pick (Equiv.swap 0 1) t (by decide) = 1 := by
  decide +kernel
example : 2 * #{σ : Equiv.Perm (Fin 2) | pick σ s (by decide) = pick σ t (by decide)} = 2 := by
  decide +kernel
-- The key with weight zero contributes no tag at all.
example : #(layers 3 (![0,2] : Fin 2 → ℕ)) = 2 := by decide +kernel
end LayeredWeightedMinhashTest
