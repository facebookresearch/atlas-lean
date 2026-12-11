/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SixCycleSource

open InformationTheory InformationTheory.SixCycle

-- A boundary start and an interior start have different finite laws and entropies.
example : shannonEntropy (law 3 0) = 9 / 4 ∧ shannonEntropy (law 3 1) = 3 / 2 := by
  constructor <;> rw [block_entropy] <;> norm_num [boundary]

-- From vertex zero, the path 0→1→2→3 emits false,false,true. The first and last moves
-- use one bit each; the middle color is deterministic. The parser preserves a trailing bit.
example : encode 3 false true ![false, false, true] = [false, true] ∧
    parse 3 false true [false, true, true] = some (![false, false, true], [true]) := by decide

-- In the book's emission-before-move convention the first color is known and costs no entropy.
example (v : Fin 6) (t : ℕ) :
    shannonEntropy ((law t v).map (Fin.cons (α := fun _ : Fin (t + 1) ↦ Bool) (color v))) =
      shannonEntropy (law t v) :=
  shannonEntropy_map_of_injective _ _ (fun _ _ h ↦ (Fin.cons_inj.mp h).2)
