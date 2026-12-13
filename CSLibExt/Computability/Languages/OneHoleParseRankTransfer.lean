/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Register-order responses of one-hole parse contexts -/

@[expose] public section
namespace HoleRank

/-- **A supplied subtree meets successive sibling ranks on its path to the root.**
At a fork unequal ranks take the larger value; equal ranks increase by one.
A leaf has rank zero and perfect trees supply every possible hole rank.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered binary parses. The one-hole response is local. Defined here. -/
def eval : List Nat → Nat → Nat
  | [],r => r | s::ss,r => eval ss (if r=s then r+1 else max r s)

/-- **Two integers suffice for the full register response at an arbitrarily deep hole.**
There are a base rank $b$ and a threshold $t\le b$ for which the response on $r$
is $b$ through $t$, and thereafter the larger of $b+1$ and $r$. Every such pair
arises, and both integers are unique. Thus context equivalence means equality on
all possible inserted subtree ranks, not just a particular one-step refinement.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The complete response classification is local. Proved here. -/
theorem classify :
    let F := fun b t r : Nat => if r≤t then b else max (b+1) r
    (∀ ss : List Nat,∃! p : Nat × Nat,p.2≤p.1 ∧ ∀ r,eval ss r=F p.1 p.2 r) ∧
      ∀ b t : Nat,t≤b → ∃ ss : List Nat,∀ r,eval ss r=F b t r := by
  intro F
  have append s r z : eval (s++[z]) r=(if eval s r=z then eval s r+1 else max (eval s r) z) := by
    induction s generalizing r with
    | nil => rfl
    | cons a s ih => exact ih _
  have next b t k (tb : t≤b) : ∃ B T : Nat,T≤B ∧ ∀ r,
      (if F b t r=k then F b t r+1 else max (F b t r) k)=F B T r := by
    rcases lt_trichotomy k b with lo|eq|hi
    · exact ⟨b,t,tb,by intro r; dsimp [F]; split_ifs <;> omega⟩
    · exact ⟨b+1,b+1,le_rfl,by intro r; dsimp [F]; split_ifs <;> omega⟩
    · by_cases close : k=b+1
      · exact ⟨k,t,by omega,by intro r; dsimp [F]; split_ifs <;> omega⟩
      · exact ⟨k,k-1,by omega,by intro r; dsimp [F]; split_ifs <;> omega⟩
  have ex s : ∃ p : Nat × Nat,p.2≤p.1 ∧ ∀ r,eval s r=F p.1 p.2 r := by
    induction s using List.reverseRecOn with
    | nil => exact ⟨⟨0,0⟩,by decide,by intro r; dsimp [eval,F]; split_ifs <;> omega⟩
    | append_singleton s k ih =>
      obtain ⟨⟨b,t⟩,tb,same⟩ := ih; obtain ⟨B,T,ok,h⟩ := next b t k tb
      exact ⟨⟨B,T⟩,ok,by intro r; rw [append,same]; exact h r⟩
  constructor
  · intro s; obtain ⟨p,ok,h⟩ := ex s; refine ⟨p,⟨ok,h⟩,?_⟩; rintro ⟨b,t⟩ ⟨tb,other⟩
    have same r : F b t r=F p.1 p.2 r := (other r).symm.trans (h r)
    have base : b=p.1 := by simpa [F] using same 0
    apply Prod.ext base; dsimp only
    have hp := same p.2; have ht := same t; dsimp [F] at hp ht; split_ifs at hp ht <;> omega
  · let ramp := fun j => List.range j
    have rh j : ∀ r,eval (ramp j) r=F j j r := by
      induction j with
      | zero => intro r; change r=F 0 0 r; dsimp [F]; split_ifs <;> omega
      | succ j hyp => intro r; change eval (List.range (j+1)) r=_
                      rw [List.range_succ,append]; change (if eval (ramp j) r=j then _ else _)=_
                      rw [hyp]; dsimp [F]; split_ifs <;> omega
    intro b t le; induction b with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact ⟨[],by intro r; dsimp [eval,F]; split_ifs <;> omega⟩
    | succ b ih => by_cases h : t≤b
                   · obtain ⟨s,hs⟩ := ih h; refine ⟨s++[b+1],?_⟩
                     intro r; rw [append,hs]; dsimp [F]; split_ifs <;> omega
                   · have eq : t=b+1 := by omega
                     exact ⟨ramp (b+1),by simpa [eq] using rh (b+1)⟩

end HoleRank
