/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.HammingListMoments
import Mathlib.Tactic

namespace HammingListMomentsTest
open MathlibExt.Coding.HammingListMoments Finset

-- Two radius-one balls in the binary square cover each other twice at two centers;
-- the other two centers have one codeword apiece. The square moment is ten, not nine.
private def C : Finset (Fin 2 → Bool) := {fun _ ↦ false, fun _ ↦ true}
example : (∑ y, (members C y 1).card) = 6 ∧ (∑ y, (members C y 1).card^2) = 10 ∧
    (∑ T ∈ C.powersetCard 2, (covering T 1).card) = 2 := by decide +kernel

-- A two-word binary repetition code in length three is a perfect radius-one covering,
-- attaining the pair-moment equality without being the whole space.
private def D : Finset (Fin 3 → Bool) := {fun _ ↦ false, fun _ ↦ true}
example : ∀ y : Fin 3 → Bool, (members D y 1).card = 1 := by decide +kernel
example : (∑ y, (members D y 1).card)^2 = Fintype.card (Fin 3 → Bool) *
    ∑ c ∈ D, ∑ d ∈ D, (Hamming.ball c 1 ∩ Hamming.ball d 1).card := by
  apply (constant_iff D 1).2.mpr
  decide +kernel

end HammingListMomentsTest
