/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicKnockoutResetProfile
import Mathlib.Tactic

open Finset

-- Enumerate ordered pairs of tickets and retain the winning name under the
-- cyclic rule. The populations have the same distance to uniform but reversing
-- the two unequal shares changes the observed amplification.
private def tally (p : Fin 3 → ℕ) (i : Fin 3) := ∑ j : Fin 3,∑ k : Fin 3,
  if (if j=k ∨ j+1=k then j else k)=i then p j*p k else 0

example :
    let a : Fin 3 → ℕ := ![2,1,0]; let b : Fin 3 → ℕ := ![2,0,1]
    tally a 0=8 ∧ tally b 0=4 ∧ tally a 1=1 ∧ tally b 2=5 ∧
      3*(tally a 0-3)=5*(3*(a 0-1)) := by decide
