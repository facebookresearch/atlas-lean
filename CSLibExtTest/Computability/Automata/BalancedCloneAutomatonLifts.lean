/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.BalancedCloneAutomatonLifts
public meta import CSLibExt.Computability.Automata.BalancedCloneAutomatonLifts

open CloneBalance
private def M : DFA Bool Bool := ⟨fun s b => s && b,false,Set.univ⟩
#guard incoming M (fun _ => 1) false == 3
#guard incoming M (fun _ => 1) true == 1
example : ¬(∀ q,incoming M (fun _ => 1) q=1*Fintype.card Bool) := by decide
private def closed : DFA Bool Bool := ⟨fun s _ => s,false,Set.univ⟩
example : ∃ L : DFA Bool (Clone (fun _ : Bool => 2)),L.accepts=closed.accepts := by
  obtain ⟨L,_,_,_,lang⟩ := ((lifts closed (fun _ => 2) (by decide)).1 (by decide))
  exact ⟨L,lang⟩
