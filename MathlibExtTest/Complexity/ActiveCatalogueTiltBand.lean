/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ActiveCatalogueTiltBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate unordered retained cells from two four-label catalogues.
-- Rescale the first catalogue before sampling: the unconditional nonmatch
-- mass changes too, so dividing by a baseline retention would be incorrect.
example :
    let raw := fun (r : ℚ) (i j : Fin 4) =>
      let f : Fin 4 → ℚ := ![r,1,2,3]; let g : Fin 4 → ℚ := ![2,3,1,2]
      (f i*g j+f j*g i)/((r+6)*8)
    let read := fun r (i : Fin 3) => raw r 0 i.succ/(raw r 1 2+raw r 1 3+raw r 2 3)
    (∀ i : Fin 3,read 4 i-read 2 i=2*(read 2 i-read 1 i)) ∧
      raw 1 1 2≠raw 2 1 2 ∧ raw 1 0 1<raw 2 0 1 := by
  intro raw read; refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [read,raw]
  · norm_num [raw]
  · norm_num [raw]
