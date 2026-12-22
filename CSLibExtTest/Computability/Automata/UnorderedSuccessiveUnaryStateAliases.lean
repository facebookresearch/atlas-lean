/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnorderedSuccessiveUnaryStateAliases
public meta import CSLibExt.Computability.Automata.UnorderedSuccessiveUnaryStateAliases

import Mathlib.Tactic
open OrbitPair
private def f : Fin 3 → Fin 3 := ![1,0,0]
private def g : Fin 3 → Fin 3 := ![1,0,1]
example : fits f g ∧ g≠f := by unfold fits; decide
-- A branch two steps deep makes the orientation of this three-cycle rigid.
private def deep : Fin 5 → Fin 5 := ![1,2,0,0,3]
example (g : Fin 5 → Fin 5) (obs : fits deep g) : g=deep := by
  by_contra ne; have bad := (obstruction deep).1 ⟨g,obs,ne⟩
  revert bad; decide
