/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseLeafAdjacencyOrientationConstraints
public meta import CSLibExt.Computability.Languages.ParseLeafAdjacencyOrientationConstraints

open JoinParity
#guard gap (fun i : Nat => i==1) true [(0,true,2),(1,false,3)] == 0
#guard gap (fun _ : Nat => false) true [(0,true,2),(1,false,3)] == 4
-- A one-fork request has no intervening leaves under either orientation.
example (f : Unit → Bool) (side : Bool) : gap f (f () ^^ side) []=0 := rfl

private def route (_ : Fin 3) (side : Bool) : List (Bool × Bool × Nat) :=
  if side then [(true,true,0)] else []

-- Two named witnesses cover the only link. Erasing one is safe; erasing both is not.
example (b : Nat) :
    (∀ D ⊆ ({0,1} : Finset (Fin 3)), D.card ≤ b → ∀ f : Bool → Bool,
      (∀ k ∈ ({0,1} : Finset (Fin 3)) \ D,∀ s,gap f (f false ^^ s) (route k s)=0) →
        ∀ s,gap f (f false ^^ s) (route 2 s)=0) ↔ b<2 := by
  classical
  let line := fun i : Fin 2 => decide (i.val=1)
  have all k x : touches (fun _ : Fin 3 => false) route k x := by
    cases x
    · exact Or.inl rfl
    · exact Or.inr ⟨true,true,0,by simp [route]⟩
  have form := resilient (fun _ : Fin 3 => false) route (fun _ => false) 2 1 line
    (fun _ => id) {0,1} b (by intro x; apply iff_of_true (all ..); cases x
                              · exact ⟨0,rfl⟩
                              · exact ⟨1,rfl⟩) (by decide) (fun k i _ _ _ _ _ => ⟨all ..,all ..⟩)
    (by intro k s; cases s <;> rfl)
  simpa [all] using form
