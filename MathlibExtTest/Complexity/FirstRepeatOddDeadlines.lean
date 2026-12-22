/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FirstRepeatOddDeadlines
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count all six-bit productive words at bias one quarter. A sterile
-- catalogue with odds one sixteenth survives at every cutoff. Compare
-- the actual hazards of the odd tick and its following even tick.
example :
    let survive := fun (n : ℕ) => 4^6+16*∑ w : Fin 64,
      let ticks := ∏ i : Fin 6,(if w.val.testBit i.val then 1 else (3:ℕ))
      if (List.range (n-1)).all (fun j => w.val.testBit j != w.val.testBit (j+1)) then ticks else 0
    let oddBetter := fun (n : ℕ) =>
      (survive (n-1)-survive n)*survive n>(survive n-survive (n+1))*survive (n-1)
    ¬oddBetter 3 ∧ oddBetter 5 := by decide
