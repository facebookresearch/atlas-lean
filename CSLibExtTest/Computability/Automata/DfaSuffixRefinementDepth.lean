/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaSuffixRefinementDepth
public meta import CSLibExt.Computability.Automata.DfaSuffixRefinementDepth

open SuffixDepth
private def m : DFA Unit (Fin 3) := ⟨fun i _ => if i=0 then 1 else 2,0,{2}⟩
example : (layer m 0).r 0 1 := by
  intro w h; have : w=[] := List.length_eq_zero_iff.mp (by omega); subst w
  change (0 : Fin 3)=2 ↔ 1=2; decide
example : ¬(layer m 1).r 0 1 := by
  intro h; have := h [()] (by decide); change ((1 : Fin 3)=2 ↔ (2 : Fin 3)=2) at this
  exact (by decide : ¬((1 : Fin 3)=2 ↔ (2 : Fin 3)=2)) this
