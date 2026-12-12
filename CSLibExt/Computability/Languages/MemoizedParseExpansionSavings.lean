/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Diminishing returns from caching acyclic production expansions -/

@[expose] public section
namespace MemoYield
open Finset

/-- **The expansion log records how many copies of each production must actually run.**
Rows are supplied in parent-before-child order for an acyclic directory. Each row
contains a name and the multiplicity of every child in its right side. A cache hit
reuses a previous expansion; a requested cached name consequently expands just once.
The update also makes sense on any finite row schedule, without an acyclicity proof.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions and parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary productions. This expansion directory is local. Defined here. -/
def journal {I : Type*} [DecidableEq I] (C : Finset I) :
    List (I × (I → Nat)) → (I → Nat) → List (I × Nat)
  | [],_ => []
  | (x,mul)::rows,d =>
    let k := if x ∈ C then min 1 (d x) else d x
    (x,k)::journal C rows (fun j => d j+k*mul j)

/-- **An expansion bill charges a nonnegative price per executed copy of each named production.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions and parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies productions. The prices are local. Defined here. -/
def bill {I : Type*} (price : I → Nat) (log : List (I × Nat)) :=
  (log.map (fun z => price z.1*z.2)).sum

private theorem capSquare (c d a : Prop) [Decidable c] [Decidable d] [Decidable a]
    {P Q U V : Nat} (sub : c → d) (le : Q ≤ P ∧ U ≤ P ∧ V ≤ Q ∧ V ≤ U)
    (save : U + Q ≤ P + V) (alive : P = 0 ↔ V = 0) :
    let p := if c then min 1 P else P; let q := if d then min 1 Q else Q
    let u := if a ∨ c then min 1 U else U; let v := if a ∨ d then min 1 V else V
    q ≤ p ∧ u ≤ p ∧ v ≤ q ∧ v ≤ u ∧ u+q ≤ p+v := by
  have oneQ : min 1 Q=min 1 P := by omega
  have oneU : min 1 U=min 1 P := by omega
  have oneV : min 1 V=min 1 P := by omega
  by_cases hc : c
  · have hd := sub hc; simp [hc,hd,oneQ,oneU,oneV]
  · by_cases hd : d <;> by_cases ha : a <;>
      simp only [hc,hd,ha,or_true,or_false,ite_true,ite_false,oneQ,oneU,oneV] <;> omega

/-- **Caching more productions cannot increase work, and the marginal benefit decreases.**
No cache choice changes which rows run. For two nested cache sets compare the same
additional cache name on both schedules. Its saving on the larger cache is at most
its saving on the smaller. Arbitrary repeated child occurrences and arbitrary joint
root demands are allowed, including names never requested.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions and parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary parse expansions. The caching inequalities are local. Proved here. -/
theorem savings {I : Type*} [DecidableEq I] (rows : List (I × (I → Nat))) (d : I → Nat)
    (price : I → Nat) (C D : Finset I) (sub : C ⊆ D) (a : I) :
    let W := fun S => bill price (journal S rows d)
    (journal C rows d).map (fun z => decide (0 < z.2))=
      (journal D rows d).map (fun z => decide (0 < z.2)) ∧
      W D ≤ W C ∧ W (insert a C)+W D ≤ W C+W (insert a D) := by
  intro W
  let tally (S : Finset I) (i : I) (k : Nat) := if i ∈ S then min 1 k else k
  have zero (S : Finset I) (i k) : tally S i k=0 ↔ k=0 := by dsimp [tally]; split <;> omega
  have four (xs : List (I × (I → Nat))) (P Q U V : I → Nat)
      (ord : ∀ i,Q i ≤ P i ∧ U i ≤ P i ∧ V i ≤ Q i ∧ V i ≤ U i)
      (gain : ∀ i,U i+Q i ≤ P i+V i) (alive : ∀ i,P i=0 ↔ V i=0) :
      (journal C xs P).map (fun z => decide (0 < z.2))=
        (journal D xs Q).map (fun z => decide (0 < z.2)) ∧
      bill price (journal D xs Q) ≤ bill price (journal C xs P) ∧
      bill price (journal (insert a C) xs U)+bill price (journal D xs Q) ≤
        bill price (journal C xs P)+bill price (journal (insert a D) xs V) := by
    induction xs generalizing P Q U V with
    | nil => exact ⟨rfl,le_rfl,le_rfl⟩
    | cons row xs ih =>
      obtain ⟨x,m⟩ := row
      let p := tally C x (P x); let q := tally D x (Q x)
      let u := tally (insert a C) x (U x); let v := tally (insert a D) x (V x)
      have ox := ord x; have gx := gain x; have ax := alive x
      have cmp : q ≤ p ∧ u ≤ p ∧ v ≤ q ∧ v ≤ u ∧ u+q ≤ p+v := by
        simpa only [p,q,u,v,tally,mem_insert] using
          capSquare (x ∈ C) (x ∈ D) (x=a) (fun m => sub m) ox gx ax
      have zp : p=0 ↔ P x=0 := zero ..; have zq : q=0 ↔ Q x=0 := zero ..
      have zv : v=0 ↔ V x=0 := zero ..
      let next (R : I → Nat) (k : Nat) := fun i => R i+k*m i
      have nOrd i : next Q q i ≤ next P p i ∧ next U u i ≤ next P p i ∧
          next V v i ≤ next Q q i ∧ next V v i ≤ next U u i := by
        obtain ⟨o₁,o₂,o₃,o₄⟩ := ord i; obtain ⟨c₁,c₂,c₃,c₄,_⟩ := cmp
        exact ⟨Nat.add_le_add o₁ (Nat.mul_le_mul_right _ c₁),
          Nat.add_le_add o₂ (Nat.mul_le_mul_right _ c₂),
          Nat.add_le_add o₃ (Nat.mul_le_mul_right _ c₃),
          Nat.add_le_add o₄ (Nat.mul_le_mul_right _ c₄)⟩
      obtain ⟨logs,mon,saved⟩ := ih (next P p) (next Q q) (next U u) (next V v) nOrd (by
        intro i; have t := Nat.mul_le_mul_right (m i) cmp.2.2.2.2; simp only [Nat.add_mul] at t
        have h := gain i; dsimp only [next]; omega) (by
        intro i; simp only [next,Nat.add_eq_zero_iff,Nat.mul_eq_zero,alive i,zp,zv,ax])
      change (decide (0 < p)::_)=(decide (0 < q)::_) ∧ price x*q+_ ≤ price x*p+_ ∧
        (price x*u+_)+(price x*q+_) ≤ (price x*p+_)+(price x*v+_)
      have act : (0 < p) ↔ 0 < q := by omega
      refine ⟨congrArg₂ List.cons (by simp only [act]) logs,
        Nat.add_le_add (Nat.mul_le_mul_left _ cmp.1) mon,?_⟩
      change (price x*u+bill price (journal (insert a C) xs (next U u)))+
        (price x*q+bill price (journal D xs (next Q q))) ≤
        (price x*p+bill price (journal C xs (next P p)))+
        (price x*v+bill price (journal (insert a D) xs (next V v)))
      have t := Nat.mul_le_mul_left (price x) cmp.2.2.2.2; simp only [Nat.mul_add] at t; omega
  exact four rows d d d d (by simp) (by simp) (by simp)

end MemoYield
