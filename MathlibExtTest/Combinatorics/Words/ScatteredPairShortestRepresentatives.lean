/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ScatteredPairShortestRepresentatives
public meta import MathlibExt.Combinatorics.Words.ScatteredPairShortestRepresentatives

open PairShadow
private def w (i : Fin 5) := i.val%2==0
example : Seen w true true := ⟨0,2,by decide,rfl,rfl⟩
example : Seen w true false := ⟨0,1,by decide,rfl,rfl⟩
example : Seen w false true := ⟨1,2,by decide,rfl,rfl⟩

private def compact (i : Fin 4) := i==0 || i==3
example : Same w compact := by unfold Same Seen; decide
example (m : Nat) (y : Fin m → Bool) (h : Same w y) : 4 ≤ m := by
  have e := ((shortest w).2.2.2 y h).1
  change (Finset.univ.filter (fun i : Fin 5 =>
    (∀ j,w j=w i → i ≤ j) ∨ ∀ j,w j=w i → j ≤ i)).card ≤ Fintype.card (Fin m) at e
  exact (by convert e using 1 <;> first | decide | simp)
