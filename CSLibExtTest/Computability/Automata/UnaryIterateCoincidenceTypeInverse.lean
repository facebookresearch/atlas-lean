/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnaryIterateCoincidenceTypeInverse
public meta import CSLibExt.Computability.Automata.UnaryIterateCoincidenceTypeInverse

open OrbitBins
#guard hits (fun _ : Bool => true) 0 2 == 1
#guard hits (fun _ : Bool => true) 1 2 == 2

-- The inventory does not specify which first-level state receives a second-level branch.
private def f (i : Fin 5) : Fin 5 := if i.val < 3 then 0 else 1
private def g (i : Fin 5) : Fin 5 := if i.val < 3 then 0 else if i.val=3 then 1 else 2
example : (∀ t : Fin 4, ∀ p : Fin 4,hits f t p=hits g t p) ∧
    (Finset.univ.filter (fun x => f x=1)).card≠(Finset.univ.filter (fun x => g x=1)).card := by
  decide
