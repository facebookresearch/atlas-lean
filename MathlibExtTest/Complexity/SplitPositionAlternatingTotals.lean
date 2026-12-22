/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SplitPositionAlternatingTotals
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- For two distinct stock totals, take split tickets proportional to
-- repetitions times the two bag sizes. Count all actual ordered slot
-- pairs in each repeated rectangle: even the complete nonnegative
-- displacement histograms agree before a common renormalization.
example :
    let read := fun (n : ℕ) (w : Fin 6 → ℕ) d => ∑ k : Fin 6,w k*
      (∑ i ∈ range (k.val+1),∑ j ∈ range (n-(k.val+1)),if i=j+d then 1 else 0)
    let a := read 9 ![1,2,4,2,2,2]; let b := read 11 ![1,2,2,2,2,2]
    ∀ d : Fin 7,a d.val=b d.val := by
  intro read a b d; fin_cases d <;> decide
