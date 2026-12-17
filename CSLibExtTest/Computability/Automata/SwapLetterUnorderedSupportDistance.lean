/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.SwapLetterUnorderedSupportDistance
public meta import CSLibExt.Computability.Automata.SwapLetterUnorderedSupportDistance

open SwapRead Finset
#guard report (fun _ : Unit => (0:Fin 3)) (fun _ => 1) (Equiv.swap 0 1) () == {0,1}
#guard report (fun _ : Unit => (1:Fin 3)) (fun _ => 2) (Equiv.swap 0 1) () != {1,2}
-- With two adjacent probes on a three-name path, both probes together identify the registration.
example (g : Equiv.Perm (Fin 3)) (h : ∀ j : Bool,
    report (fun b => if b then 1 else 0) (fun b => if b then 2 else 1) g j=
      report (fun b => if b then 1 else 0) (fun b => if b then 2 else 1) (Equiv.refl _) j) :
    g=Equiv.refl _ := by
  by_contra ne
  obtain ⟨x,y,xy,cut⟩ := (boundary (fun b : Bool => if b then (1:Fin 3) else 0)
    (fun b => if b then 2 else 1) (by decide) (fun _ => 1) (Equiv.refl _)).1 g ne
  have none j := fun m => cut j m (h j)
  have bad : ∀ a b : Fin 3,a≠b → ∃ j : Bool,¬(((if j then 1 else 0)=a ∨ (if j then 1 else 0)=b) ↔
      ((if j then 2 else 1)=a ∨ (if j then 2 else 1)=b)) := by decide
  obtain ⟨j,m⟩ := bad x y xy; exact none j m
