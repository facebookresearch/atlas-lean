/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.FixedSizeSuccessorImageFibers
public meta import CSLibExt.Computability.Automata.FixedSizeSuccessorImageFibers

import Mathlib.Tactic
open Finset ImagePanel
private def f (i : Fin 5) : Finset (Fin 5) := if i=0 then {0} else if i≤2 then {1,2} else {3,4}
example : partition f := by unfold partition; decide
private def g (i : Fin 5) : Finset (Fin 5) := if i=0 then {0} else
  if i=1 ∨ i=3 then {1,3} else {2,4}
-- Both pairs are oversized when only one state is omitted. The singleton does not resolve them.
example : f 1≠g 1 ∧ ∀ S : Finset (Fin 5),S.card=4 → (S.image f).card=(S.image g).card := by
  constructor; · decide
  apply (identify f g (by unfold partition; decide) (by unfold partition; decide)
    ⟨0,by decide⟩ ⟨0,by decide⟩ 2 (by decide)).2
  decide
