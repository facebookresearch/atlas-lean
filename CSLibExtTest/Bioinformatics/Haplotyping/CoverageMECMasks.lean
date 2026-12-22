/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Haplotyping.CoverageMECMasks

/-! # Tests for the bit masks of groups of covering rows -/

namespace CSLibExtTest.Bioinformatics.Haplotyping.CoverageMECMasks

open Cslib.Bioinformatics.Haplotyping.CoverageMEC

-- The mask `5 = 0b101` selects the rows at positions `0` and `2` of the coverage list.
example : maskSet ([2, 0, 1] : List (Fin 3)) 5 = {2, 1} := by decide
example : setMask ([2, 0, 1] : List (Fin 3)) {2, 1} = 5 := by decide

-- Edge cases: the empty mask selects no row, and rows outside the list add no bits.
example : maskSet ([2, 0, 1] : List (Fin 3)) 0 = ∅ := by decide
example : setMask ([2, 0] : List (Fin 3)) {1} = 0 := by decide
example : setMask ([] : List (Fin 3)) Finset.univ = 0 := by decide

-- Masks of a list of length `k` are below `2 ^ k`, and decoding a mask gives back the group
-- restricted to the list.
example (S : Finset (Fin 3)) : setMask ([2, 0, 1] : List (Fin 3)) S < 2 ^ 3 :=
  setMask_lt _ S
example (S : Finset (Fin 3)) :
    maskSet ([2, 0] : List (Fin 3)) (setMask [2, 0] S) = S ∩ {2, 0} := by
  rw [maskSet_setMask]
  rfl

end CSLibExtTest.Bioinformatics.Haplotyping.CoverageMECMasks
