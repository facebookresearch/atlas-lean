/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourBallotQuorumTieJump
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Four independent ballots, each absent, no, or yes. Count only ties
-- with at least two present. Compare the two actual turnout policies.
example :
    let tie := fun (abs no yes : ℕ) => ∑ w : Fin 81,
      let digit := fun i : Fin 4 => w.val/(3^i.val)%3
      let y := ∑ i : Fin 4,if digit i=2 then 1 else (0:ℕ)
      let n := ∑ i : Fin 4,if digit i=1 then 1 else (0:ℕ)
      if 0<y ∧ y=n then ∏ i : Fin 4,(![abs,no,yes] : Fin 3 → ℕ) ⟨digit i,Nat.mod_lt _ (by decide)⟩ else 0
    tie 0 7 1*15^4<tie 7 7 1*8^4 ∧ tie 3 3 1*4^4<tie 0 3 1*7^4 := by decide
