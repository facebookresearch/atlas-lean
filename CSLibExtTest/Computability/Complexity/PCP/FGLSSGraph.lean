/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PCP.FGLSSGraph
import Mathlib.SetTheory.Cardinal.Finite

namespace Cslib.Complexity.PCP

private def oneQuery (_ : List Bool × List Bool) : List ℕ := [9]
private def acceptAll (_ : List Bool × List Bool × List Bool) : Bool := true
private def emptyCoins : Fin 0 → Bool := Fin.elim0

private def oneView (bit : Bool) : FGLSSView oneQuery acceptAll [] 0 :=
  ⟨emptyCoins, fun _ => bit, rfl⟩

-- With one position and no random bits, either answer is a vertex and there are no others.
example : Nat.card (FGLSSView oneQuery acceptAll [] 0) = 2 := by
  let e : FGLSSView oneQuery acceptAll [] 0 ≃ Bool :=
    { toFun := fun v => v.answer ⟨9, by simp [oneQuery]⟩
      invFun := oneView
      left_inv := fun v => by
        apply FGLSSView.eq_of_coins_eq_of_answers_eq (Subsingleton.elim _ _)
        intro p _ hp
        have hp' : p = 9 := by simpa [oneQuery] using hp
        subst p
        rfl
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

example : (fglssGraph oneQuery acceptAll [] 0).Adj (oneView false) (oneView true) := by
  exact fglssGraph_adj_iff.mpr ⟨9, by simp [oneQuery], by simp [oneQuery], Bool.noConfusion⟩

-- Different seeds that agree at a shared query are not adjacent.
private def oneQueryView (seed bit : Bool) : FGLSSView oneQuery acceptAll [] 1 :=
  ⟨fun _ => seed, fun _ => bit, rfl⟩

example : ¬ (fglssGraph oneQuery acceptAll [] 1).Adj
    (oneQueryView false true) (oneQueryView true true) := by
  intro h
  obtain ⟨_, _, _, hne⟩ := fglssGraph_adj_iff.mp h
  exact hne rfl

-- Cross-seed views with opposite bits but disjoint query lists are not adjacent.
private def separateQueries (input : List Bool × List Bool) : List ℕ :=
  if input.2 = [true] then [4] else [9]

example : ¬ (fglssGraph separateQueries acceptAll [] 1).Adj
    (⟨fun _ => false, fun _ => false, rfl⟩ : FGLSSView separateQueries acceptAll [] 1)
    (⟨fun _ => true, fun _ => true, rfl⟩ : FGLSSView separateQueries acceptAll [] 1) := by
  intro h
  obtain ⟨p, hp, hq, _⟩ := fglssGraph_adj_iff.mp h
  have hp' : p = 9 := by simpa [separateQueries, List.ofFn_succ] using hp
  have hq' : p = 4 := by simpa [separateQueries, List.ofFn_succ] using hq
  omega

-- A verifier asking the same question twice cannot accept the inconsistent reply [0,1].
private def repeatQuery (_ : List Bool × List Bool) : List ℕ := [9, 9]
private def demandInconsistent (input : List Bool × List Bool × List Bool) : Bool :=
  input.2.2 == [false, true]

example : IsEmpty (FGLSSView repeatQuery demandInconsistent [] 1) := by
  refine ⟨fun v => ?_⟩
  have h9 : 9 ∈ (repeatQuery ([], List.ofFn v.coins)).toFinset := by simp [repeatQuery]
  have h := v.accepted
  change ([v.answer ⟨9, h9⟩, v.answer ⟨9, h9⟩] == [false, true]) = true at h
  cases v.answer ⟨9, h9⟩ <;> simp_all

-- Acceptance in the original query order: positions 9,4,9 receive bits 1,0,1.
private def orderedQueries (_ : List Bool × List Bool) : List ℕ := [9, 4, 9]
private def checkOrder (input : List Bool × List Bool × List Bool) : Bool :=
  input.2.2 == [true, false, true]

example : ∃ v : FGLSSView orderedQueries checkOrder [] 0,
    v.coins = emptyCoins ∧ ∀ p, v.answer p = (p.val == 9) :=
  (accepts_iff_exists_fglssView emptyCoins (fun p => p == 9)).mp (by decide)

end Cslib.Complexity.PCP
