/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Leaf adjacency requests under fork reversals -/

@[expose] public section
namespace JoinParity

/-- **Count intervening leaves between a tip and a chosen boundary of its subtree.**
Each path entry names a fork, records the original child direction, and gives the
number of sibling leaves minus one. A wrong turn exposes that entire sibling.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parse forks. The boundary gap is local. Defined here. -/
def gap {I : Type*} (flip : I → Bool) (endBit : Bool) : List (I × Bool × Nat) → Nat
  | [] => 0
  | (i,t,n)::p => (if (t ^^ flip i)=endBit then 0 else n+1)+gap flip endBit p

/-- **A request touches the joining fork and the forks on its two descendant paths.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks. The request support is local. Defined here. -/
def touches {I K : Type*} (root : K → I) (path : K → Bool → List (I × Bool × Nat)) k x :=
  x=root k ∨ ∃ side t n,(x,t,n) ∈ path k side

/-- **A target adjacency survives erasures exactly when every link has enough covering reports.**
Start with leaf pairs known to be adjacent in a reference orientation. Their two
facing boundary gaps must still vanish after any changes of fork orientation.
List the target's fork path in order. Cutting any link separates its endpoints;
a request's path meeting both sides contains both endpoints of that link. Under
these tree separation conditions, to force the target after losing up to $b$
selected reports, every link must be covered by more than $b$ selected requests.
Off-path overlaps cannot route around an uncovered link. A one-fork target has
no links and needs no report.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
parse shapes. The adjacency implication and erasure criterion are local. Proved here. -/
theorem resilient {I K : Type*} [DecidableEq K] (root : K → I)
    (path : K → Bool → List (I × Bool × Nat)) [∀ k, DecidablePred (touches root path k)]
    (ref : I → Bool) (goal : K) (m : Nat)
    (line : Fin (m + 1) → I) (cut : Fin m → I → Bool) (S : Finset K) (b : Nat)
    (shape : ∀ x, touches root path goal x ↔ ∃ i, line i = x)
    (split : ∀ i, cut i (line i.castSucc) ≠ cut i (line i.succ))
    (geodesic : ∀ k i x y, touches root path k x → touches root path k y → cut i x ≠ cut i y →
      touches root path k (line i.castSucc) ∧ touches root path k (line i.succ))
    (reference : ∀ k side, gap ref (ref (root k) ^^ side) (path k side) = 0) :
    let adj := fun f k => ∀ side,gap f (f (root k) ^^ side) (path k side)=0
    let track := fun i : Fin m => S.filter (fun k =>
      touches root path k (line i.castSucc) ∧ touches root path k (line i.succ))
    (∀ D ⊆ S,D.card≤b → ∀ f,(∀ k ∈ S \ D,adj f k) → adj f goal) ↔ ∀ i,b<(track i).card := by
  classical
  intro adj track
  have zero (f : I → Bool) b p : gap f b p=0 ↔ ∀ i t n,(i,t,n) ∈ p → (t ^^ f i)=b := by
    induction p with
    | nil => simp [gap]
    | cons x p ih =>
      obtain ⟨i,t,n⟩ := x
      have all : (∀ j u m,(j,u,m) ∈ (i,t,n)::p → (u ^^ f j)=b) ↔
          (t ^^ f i)=b ∧ ∀ j u m,(j,u,m) ∈ p → (u ^^ f j)=b := by
        constructor
        · intro h; exact ⟨h _ _ _ (List.mem_cons_self ..),fun j u m e => h _ _ _ (.tail _ e)⟩
        · rintro ⟨head,tail⟩ j u m e; rcases List.mem_cons.mp e with eq|eq
          · obtain ⟨rfl,rfl,rfl⟩ : j=i ∧ u=t ∧ m=n := by simpa using eq
            exact head
          · exact tail _ _ _ eq
      rw [all,gap]; by_cases m : (t ^^ f i)=b <;> simp [m,ih]
  let mask := fun (f : I → Bool) i => f i ^^ ref i
  have twist (u v r s t b : Bool) (old : (t ^^ r)=(s ^^ b)) :
      ((t ^^ u)=(v ^^ b)) ↔ (u ^^ r)=(v ^^ s) := by decide +revert
  have local' f k : adj f k ↔ ∀ x,touches root path k x → mask f x=mask f (root k) := by
    constructor
    · intro ok x hit; rcases hit with rfl|⟨side,t,n,h⟩; · rfl
      have old := (zero ..).1 (reference k side) x t n h
      exact (twist _ _ _ _ _ _ old).1 ((zero ..).1 (ok side) x t n h)
    · intro ok side; apply (zero ..).2; intro j t n h
      exact (twist _ _ _ _ _ _ ((zero ..).1 (reference k side) j t n h)).2
        (ok j (Or.inr ⟨side,t,n,h⟩))
  constructor
  · intro force i; by_contra! small
    let f := fun x => ref x ^^ cut i x
    have val x : mask f x=cut i x := by dsimp [mask,f]; cases ref x <;> cases cut i x <;> rfl
    have obs k (h : k ∈ S \ track i) : adj f k := by
      apply (local' ..).2; intro x hit; rw [val,val]; by_contra ne
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,
        geodesic k i x (root k) hit (Or.inl rfl) ne⟩)
    have target := (local' ..).1 (force (track i) (Finset.filter_subset ..) small f obs)
    have left := target _ ((shape _).2 ⟨i.castSucc,rfl⟩)
    have right := target _ ((shape _).2 ⟨i.succ,rfl⟩); rw [val,val] at left right
    exact split i (left.trans right.symm)
  · intro cover D sub size f obs; apply (local' ..).2
    have next i : mask f (line (Fin.castSucc i))=mask f (line (Fin.succ i)) := by
      have ns : ¬track i ⊆ D := fun h =>
        (not_le_of_gt (cover i)) ((Finset.card_le_card h).trans size)
      obtain ⟨k,rep,keep⟩ := Finset.not_subset.mp ns; obtain ⟨ks,a,b⟩ := Finset.mem_filter.mp rep
      have e := (local' ..).1 (obs k (Finset.mem_sdiff.mpr ⟨ks,keep⟩))
      exact (e _ a).trans (e _ b).symm
    have constant (i : Fin (m+1)) : mask f (line i)=mask f (line 0) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => exact (next j).symm.trans ih
    intro x hx; obtain ⟨i,rfl⟩ := (shape x).1 hx
    obtain ⟨j,eq⟩ := (shape (root goal)).1 (Or.inl rfl)
    rw [←eq]; exact (constant i).trans (constant j).symm

end JoinParity
