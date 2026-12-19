/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Output-sensitive accounting for exhaustive prefix-oracle search -/

@[expose] public section
namespace WitnessVisits
open Finset

/-- **The extendibility query reports whether a full witness starts with this prefix.**
Witnesses form a finite set of bit strings. The algorithm may query a prefix with no
witness below it, including the empty prefix for an empty family.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text discusses locating a
certificate with decision queries. Defined here. -/
def live (W : Finset (List Bool)) (p : List Bool) := decide (∃ w ∈ W, p <+: w)

/-- **The frontier at depth $k$ contains precisely the successful queries at that depth.**
The empty prefix is queried first. Each successful prefix generates both of its one-bit
extensions; no extension of a failed prefix is queried. A frontier is a set of prefixes,
not a multiset of full certificates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text discusses locating a
certificate with decision queries. Defined here. -/
def front (test : List Bool → Bool) : Nat → Finset (List Bool)
  | 0 => if test [] then {[]} else ∅
  | k+1 => (((front test k).image (·++[false])) ∪ ((front test k).image (·++[true]))).filter
      (fun p => test p=true)

/-- **The oracle bill counts a root query and every candidate queried at a subsequent depth.**
Both extensions of each live prefix are tested, whether or not either particular
extension succeeds. Calls at the final depth count even though their children are not tested.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text discusses locating a
certificate with decision queries. Defined here. -/
def bill (test : List Bool → Bool) : Nat → Nat
  | 0 => 1 | k+1 => bill test k+
      (((front test k).image (·++[false])) ∪ ((front test k).image (·++[true]))).card

/-- **A live certificate prefix is charged for both children exactly once.**
For a finite set of equal-length binary certificates, the final frontier is exactly that
set. At every depth up to the certificate length the frontier is the image under prefix
truncation. The exact call count is one plus twice the sum of the sizes of these images
at proper depths. In particular the root call remains for an empty witness family.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text discusses locating a
certificate with decision queries. Proved here. -/
theorem enumeration (W : Finset (List Bool)) (n : Nat) (len : ∀ w ∈ W, w.length = n) :
    (∀ k≤n, front (live W) k=W.image (List.take k)) ∧ front (live W) n=W ∧
    bill (live W) n=1+2*((List.range n).map (fun d => (W.image (List.take d)).card)).sum := by
  have lv (p) : live W p ↔ ∃ w ∈ W,p <+: w := by simp [live]
  have spec (k : Nat) (p : List Bool) : p ∈ front (live W) k ↔ p.length=k ∧ live W p := by
    induction k generalizing p with
    | zero => by_cases h : live W [] <;> simp [front,h]; all_goals grind [List.length_eq_zero_iff]
    | succ k ih =>
      simp only [front,mem_filter,mem_union,mem_image]; constructor
      · rintro ⟨(⟨q,m,rfl⟩|⟨q,m,rfl⟩),h⟩ <;> exact ⟨by simp [((ih q).1 m).1],h⟩
      · rintro ⟨le,h⟩; refine ⟨?_,h⟩
        induction p using List.reverseRecOn with
        | nil => simp at le
        | append_singleton q b _ =>
          have lk : q.length=k := by simpa using le
          obtain ⟨w,m,pre⟩ := (lv _).1 h
          have m := (ih q).2 ⟨lk,(lv _).2 ⟨w,m,(List.prefix_append ..).trans pre⟩⟩
          cases b <;> simp [m]
  have layer (k : Nat) (le : k≤n) : front (live W) k=W.image (List.take k) := by
    ext p; rw [spec,mem_image]; constructor
    · rintro ⟨eq,h⟩; obtain ⟨w,m,pre⟩ := (lv _).1 h
      exact ⟨w,m,by simpa only [eq] using (List.prefix_iff_eq_take.mp pre).symm⟩
    · rintro ⟨w,m,rfl⟩; exact ⟨by simp [len w m,min_eq_left le],(lv _).2 ⟨w,m,List.take_prefix ..⟩⟩
  have next (S : Finset (List Bool)) :
      ((S.image (·++[false])) ∪ (S.image (·++[true]))).card=2*S.card := by
    have dis : Disjoint (S.image (·++[false])) (S.image (·++[true])) := by
      apply disjoint_left.mpr; intro w h j; obtain ⟨p,_,rfl⟩ := mem_image.mp h
      obtain ⟨q,_,eq⟩ := mem_image.mp j; have := congrArg List.getLast? eq; simp at this
    rw [card_union_of_disjoint dis,
      card_image_of_injective _ (fun _ _ e => List.append_cancel_right e),
      card_image_of_injective _ (fun _ _ e => List.append_cancel_right e)]; omega
  have cost (k : Nat) (le : k≤n) : bill (live W) k=
      1+2*((List.range k).map (fun d => (W.image (List.take d)).card)).sum := by
    induction k with
    | zero => simp [bill]
    | succ k ih => rw [bill,next,ih (by omega),layer k (by omega),List.range_succ]; simp; omega
  refine ⟨layer,?_,cost n le_rfl⟩; ext p; rw [layer _ le_rfl,mem_image]; constructor
  · rintro ⟨w,m,eq⟩; rw [←len w m,List.take_length] at eq; simpa [←eq] using m
  · intro m; exact ⟨p,m,by rw [←len p m]; simp⟩

end WitnessVisits
