/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AnonymousParityPairPanelDistance
public meta import CSLibExt.Complexity.BooleanFunctions.AnonymousParityPairPanelDistance

import Mathlib.Tactic
open ParityDuo
private def triple (j : Fin 3) (x : Bool × Bool) :=
  if j=0 then x.1 else if j=1 then x.2 else x.1 ^^ x.2
-- For a four-input group, the three nonzero probes attain the unit-price bound.
example : ∀ a b : Bool × Bool,a≠(false,false) → b≠(false,false) → a≠b →
    ((Finset.univ : Finset (Fin 3)).filter (fun j => triple j a && triple j b)).card=1 := by decide
-- An unbalanced design has a strict price ceiling on the least protected pair.
open Finset in
example : (∑ j : Fin 3,if triple j (true,false) && triple j (false,true) then
    (if j=2 then 1 else 3 : Nat) else 0)=1 := by decide
