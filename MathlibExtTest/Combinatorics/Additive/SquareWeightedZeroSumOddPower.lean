/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

open MetaMathlibExt

-- For p = 6 and r = 3, a single term 2 has a zero sum with a nonunit square weight.
-- Independently check both square roots and both products, without the lifting theorem.
example : (3 : ZMod 6) ∈ squareSet 6 ∧ (108 : ZMod 216) ∈ squareSet 216 ∧
    (3 : ZMod 6) * 2 = 0 ∧ (108 : ZMod 216) * 2 = 0 := by
  exact ⟨mem_squareSet_iff.mpr ⟨by decide, 3, by decide⟩,
    mem_squareSet_iff.mpr ⟨by decide, 18, by decide⟩, by decide, by decide⟩

-- A separate client checks the exact conclusion at this composite modulus.
example (h : HasWeightedZeroSum (squareSet 6)
    (fun i : Fin 1 => (ZMod.cast (![2] i : ZMod (6 ^ 3)) : ZMod 6))) :
    HasWeightedZeroSum (squareSet (6 ^ 3)) (![2] : Fin 1 → ZMod (6 ^ 3)) :=
  squareWeightedZeroSum_of_reduction_oddPower 6 3 1 (by decide) ⟨1, rfl⟩ ![2] h
