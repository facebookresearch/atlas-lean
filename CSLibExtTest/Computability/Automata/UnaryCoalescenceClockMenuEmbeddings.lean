/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnaryCoalescenceClockMenuEmbeddings
public meta import CSLibExt.Computability.Automata.UnaryCoalescenceClockMenuEmbeddings

import Mathlib.Tactic
open MergeClock
example : measures (fun i j : Bool => if i=j then 0 else 1) (fun _ => false) := by
  intro i j k; cases k with
  | zero => simp
  | succ k => rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
              by_cases eq : i=j <;> simp [eq]

private def up : Fin 3 → Fin 3 := ![0,0,1]
example : up 0=up 1 ∧ up 1≠up 2 ∧ up (up 1)=up (up 2) := by decide
