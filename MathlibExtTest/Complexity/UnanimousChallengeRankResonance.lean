/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimousChallengeRankResonance
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count all named outcomes directly from ticket weights. Both special
-- surfaces occur already at integer rosters. The winning raw pair
-- counts tie across the indicated reorderings, the triple counts do not.
example :
    let tally := fun (w : Fin 3 → ℕ) (k : ℕ) => ∑ i,∑ j,if i<j then w i*(w j)^k else 0
    let a : Fin 3 → ℕ := ![29,14,35]; let b : Fin 3 → ℕ := ![14,35,29]
    let c : Fin 3 → ℕ := ![5,20,12]; let d : Fin 3 → ℕ := ![12,20,5]
    tally a 2=tally b 2 ∧ tally a 3≠tally b 3 ∧ tally c 2=tally d 2 ∧ tally c 3≠tally d 3 := by
  decide
