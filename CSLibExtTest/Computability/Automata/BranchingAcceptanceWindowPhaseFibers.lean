/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.BranchingAcceptanceWindowPhaseFibers
public meta import CSLibExt.Computability.Automata.BranchingAcceptanceWindowPhaseFibers

open WindowPhase
private def step (s : Bool) (_ : Unit) := !s
#guard tally step (fun b => if b then 1 else -1) false [(),(),(),()] == 0
-- A reset self-loop at the root forces pointwise recovery despite a width of four.
example (h : Bool → ℤ) (zero : ∀ x,∀ w : List Bool,w.length=4 →
    tally (fun _ b => b) h x w=0) : ∀ x,h x=0 := by
  apply loop (fun _ b => b) false false h (fun x => ⟨[x],rfl⟩) [false] rfl
    (by decide) 4 (by decide) (by decide) zero
