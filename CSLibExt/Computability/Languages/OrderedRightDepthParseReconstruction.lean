/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A one-sided leaf-depth code for full ordered parses -/

@[expose] public section
namespace RightProfile

/-- **A full ordered parse has a terminal or an ordered fork.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary productions. The shape is local. Defined here. -/
inductive Tree where | tip | fork (l r : Tree)
  deriving DecidableEq

/-- **The trace counts right edges and stores the rightmost leaf first.**
Reversing this list reads it in ordinary left-to-right leaf order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary parses. The one-sided depth observation is local. Defined here. -/
def trace : Tree → List Nat
  | .tip => [0] | .fork l r => (trace r).map Nat.succ++trace l

/-- **Legality requires initial zero, positive later depths and rises of at most one.**
A new rightmost reading is prepended in the stored reverse order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered yields. The one-sided trace constraints are local. Defined here. -/
inductive Legal : List Nat → Prop
  | start : Legal [0]
  | next {a b s} : Legal (b::s) → 0<a → a≤b+1 → Legal (a::b::s)

private def lastDepth : Tree → Nat | .tip => 0 | .fork _ r => lastDepth r+1
private def graft : Tree → Nat → Tree
  | t,0 => .fork t .tip | .fork l r,k+1 => .fork l (graft r k) | .tip,_+1 => .tip

/-- **The ordered one-sided depths distinguish every full parse and have the stated exact range.**
Leaf labels are not observed; only the ordered shape is recovered. Unlike total
depths these measurements impose no dyadic sum condition. With reverse storage the
last element must be zero and the first element measures the current right spine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary parse shapes. The one-sided inverse is local. Proved here. -/
theorem identify (w : List Nat) : (∃! t,trace t=w) ↔ Legal w := by
  have head (t : Tree) : ∃ s,trace t=lastDepth t::s := by
    induction t with
    | tip => exact ⟨[],rfl⟩
    | fork l r _ ih => obtain ⟨s,eq⟩ := ih; simp [trace,eq,lastDepth]
  have add t k (le : k≤lastDepth t) : trace (graft t k)=(k+1)::trace t := by
    induction t generalizing k with
    | tip => have z : k=0 := by simpa [lastDepth] using le
             subst k; rfl
    | fork l r _ ih => cases k with
      | zero => rfl
      | succ k => change _ ≤ lastDepth r+1 at le
                  simp [graft,trace,ih k (by omega)]
  have pop (t : Tree) : t=.tip ∨ ∃ u k,k≤lastDepth u ∧ t=graft u k := by
    induction t with
    | tip => exact Or.inl rfl
    | fork l r _ ih => right; rcases ih with rfl|⟨u,k,le,e⟩
                       · exact ⟨l,0,Nat.zero_le _,by cases l <;> rfl⟩
                       · exact ⟨.fork l u,k+1,Nat.succ_le_succ le,congrArg (Tree.fork l) e⟩
  have sound (n : Nat) (t : Tree) (len : (trace t).length=n) : Legal (trace t) := by
    induction n using Nat.strong_induction_on generalizing t with
    | ind n ih => rcases pop t with rfl|⟨u,k,le,rfl⟩
                  · exact .start
                  · rw [add _ _ le] at len ⊢; simp only [List.length_cons] at len
                    obtain ⟨s,e⟩ := head u; have good := ih _ (by omega) u rfl
                    rw [e] at good ⊢; exact .next good (by omega) (by omega)
  constructor
  · rintro ⟨t,rfl,_⟩; exact sound _ t rfl
  · intro good; induction good with
    | start => refine ⟨.tip,rfl,?_⟩; intro t eq; rcases pop t with e|⟨u,k,le,rfl⟩
               · exact e
               · rw [add _ _ le] at eq; have h := (List.cons.inj eq).1; omega
    | @next a b s _ pos step ih =>
      obtain ⟨u,ut,unique⟩ := ih; obtain ⟨tail,e⟩ := head u; rw [ut] at e
      have depth := (List.cons.inj e).1
      have le : a-1≤lastDepth u := by omega
      refine ⟨graft u (a-1),by dsimp only; rw [add _ _ le,ut]; congr 1; omega,?_⟩
      intro t eq; rcases pop t with rfl|⟨v,k,kl,rfl⟩
      · simp [trace] at eq
      · rw [add _ _ kl] at eq; obtain ⟨v1,v2⟩ := List.cons.inj eq
        rw [unique _ v2]; congr 1; omega

end RightProfile
