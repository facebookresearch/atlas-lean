/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusChainContinuity

open Cslib.Modal Cslib.Modal.MuCalculus

private def allSuccessors : KripkeModel Nat Unit :=
  ⟨⟨0⟩, fun _ _ => True, fun _ _ => False⟩

private def stage (i _ w : Nat) : Prop := w ≤ i

private theorem increasing (i j : Nat) (h : i ≤ j) (n : Nat) : stage i n ≤ stage j n :=
  fun _ hv => Nat.le_trans hv h

private def reachesVariable : MuFormula Unit := .mu (.or (.var 1) (.dia (.var 0)))

-- A fixed point using a free variable and a diamond can be tested at the increasing union.
example (w : Nat) : sat allSuccessors (unionEnv stage) reachesVariable w ↔
    ∃ i, sat allSuccessors (stage i) reachesVariable w :=
  sat_unionEnv_iff_of_diamondLeast allSuccessors (.mu (.or (.var 1) (.dia (.var 0)))) stage
    (fun i j => ⟨max i j, le_max_left i j, le_max_right i j⟩) increasing w

-- A box can require infinitely many different stage witnesses, although each successor
-- eventually enters the union. No single stage contains all the successors.
example : sat allSuccessors (unionEnv stage) (.box (.var 0)) 0 ∧
    ¬ ∃ i, sat allSuccessors (stage i) (.box (.var 0)) 0 := by
  constructor
  · exact fun w _ => ⟨w, Nat.le_refl w⟩
  · rintro ⟨i, hi⟩
    exact Nat.not_succ_le_self i (hi (i + 1) trivial)
