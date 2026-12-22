/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Weighted counterfactual input edits for adaptive Boolean decision trees -/

@[expose] public section
namespace LeafRadius
open Finset StatMech.OSSS StatMech.OSSS.DecisionTree

/-- **A target transcript lists all literal requirements on a path to the chosen verdict.**
This list can contain contradictory requirements; such a path has no input witness.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies queries along a path.
Defined here. -/
def paths {I : Type*} [DecidableEq I] (b : Bool) : DecisionTree I → Finset (List (I × Bool))
  | .leaf v => if v=b then {[]} else ∅
  | .node i r l => (paths b l).image ((i,false)::·) ∪ (paths b r).image ((i,true)::·)

/-- **The distance between inputs charges the price of each changed coordinate once.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean input
coordinates. Defined here. -/
def distance {I : Type*} [Fintype I] (p : I → Nat) (x y : I → Bool) :=
  ∑ i,if x i=y i then 0 else p i

/-- **The exact price of reaching a verdict is the least bill of a consistent target transcript.**
The coordinate set is finite, and the fixed prices may be zero. An unreachable verdict
has no candidate. For a feasible path, overwriting its specified bits while retaining
all other input bits attains its bill. Taking the other verdict gives the weighted
counterfactual radius even when tests repeat.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines execution and the
output at a reached leaf. Proved here. -/
theorem radius {I : Type*} [DecidableEq I] [Fintype I] (p : I → Nat) (x : I → Bool)
    (t : DecisionTree I) (b : Bool) :
    let fits := fun (s : List (I × Bool)) => ∀ i,¬((i,true) ∈ s ∧ (i,false) ∈ s)
    let repair := fun (s : List (I × Bool)) i =>
      if (i,true) ∈ s then true else if (i,false) ∈ s then false else x i
    let bill := fun (s : List (I × Bool)) => ∑ i,if (i,!(x i)) ∈ s then p i else 0
    (∀ s ∈ paths b t,fits s → t.eval (repair s)=b ∧ distance p x (repair s)=bill s) ∧
    (∀ B,(∃ y,t.eval y=b ∧ distance p x y≤B) ↔ ∃ s ∈ paths b t,fits s ∧ bill s≤B) ∧
    (∀ y,t.eval y=b → ∃ s ∈ paths b t,fits s ∧ distance p x (repair s)≤distance p x y) ∧
    ((∀ y,t.eval y≠b) ∨ ∃ s ∈ paths b t,fits s ∧ t.eval (repair s)=b ∧
      IsLeast {n | ∃ y,t.eval y=b ∧ distance p x y=n} (bill s)) := by
  intro fits repair bill
  have route (y : I → Bool) (u : DecisionTree I) : u.eval y=b ↔
      ∃ s ∈ paths b u,∀ i v,(i,v) ∈ s → y i=v := by
    induction u with
    | leaf v => by_cases e : v=b <;> simp [paths,eval,e]
    | node i r l ir il =>
      simp only [paths,mem_union,mem_image]; constructor
      · intro ok; cases h : y i with
        | false => obtain ⟨s,sm,go⟩ := il.1 (by simpa [eval,h] using ok)
                   exact ⟨_,Or.inl ⟨s,sm,rfl⟩,by simp; grind⟩
        | true => obtain ⟨s,sm,go⟩ := ir.1 (by simpa [eval,h] using ok)
                  exact ⟨_,Or.inr ⟨s,sm,rfl⟩,by simp; grind⟩
      · rintro ⟨_,(⟨s,sm,rfl⟩|⟨s,sm,rfl⟩),go⟩
        · have h := go i false (by simp)
          simpa [eval,h] using il.2 ⟨s,sm,fun j v m => go j v (by simp [m])⟩
        · have h := go i true (by simp)
          simpa [eval,h] using ir.2 ⟨s,sm,fun j v m => go j v (by simp [m])⟩
  have canonical (s) (sm : s ∈ paths b t) (ok : fits s) :
      t.eval (repair s)=b ∧ distance p x (repair s)=bill s := by
    constructor
    · apply (route _ _).2; refine ⟨s,sm,?_⟩; intro i v m; cases v
      · have nt : (i,true) ∉ s := fun h => ok i ⟨h,m⟩; simp [repair,nt,m]
      · simp [repair,m]
    · apply sum_congr rfl; intro i _; specialize ok i; cases e : x i <;> simp [repair,e];
        split_ifs <;> grind
  have cheaper (y : I → Bool) (yb : t.eval y=b) :
      ∃ s ∈ paths b t,fits s ∧ bill s≤distance p x y := by
    obtain ⟨s,sm,go⟩ := (route y t).1 yb
    have ok : fits s := fun i ⟨l,r⟩ => Bool.noConfusion ((go i true l).symm.trans (go i false r))
    refine ⟨s,sm,ok,sum_le_sum (fun i _ => ?_)⟩
    by_cases m : (i,!(x i)) ∈ s
    · have ne : x i≠y i := by rw [go i _ m]; cases x i <;> decide
      simp [m,ne]
    · simp [m]
  refine ⟨canonical,?_,?_,?_⟩
  · intro B; constructor
    · rintro ⟨y,yb,h⟩; obtain ⟨s,sm,ok,c⟩ := cheaper y yb; exact ⟨s,sm,ok,c.trans h⟩
    · rintro ⟨s,sm,ok,c⟩; obtain ⟨a,e⟩ := canonical s sm ok; exact ⟨_,a,e ▸ c⟩
  · intro y yb; obtain ⟨s,sm,ok,c⟩ := cheaper y yb; exact ⟨s,sm,ok,(canonical s sm ok).2 ▸ c⟩
  · classical
    by_cases none : ∀ y,t.eval y≠b; · exact Or.inl none
    push Not at none; obtain ⟨y,yb⟩ := none; obtain ⟨s,sm,ok,_⟩ := cheaper y yb
    let S := (paths b t).filter fits
    obtain ⟨v,vm,minimal⟩ := exists_min_image S bill ⟨s,mem_filter.mpr ⟨sm,ok⟩⟩
    obtain ⟨vp,vf⟩ := mem_filter.mp vm; obtain ⟨ans,cost⟩ := canonical v vp vf
    right; refine ⟨v,vp,vf,ans,⟨_,ans,cost⟩,?_⟩
    rintro _ ⟨z,zb,rfl⟩; obtain ⟨u,um,uf,c⟩ := cheaper z zb
    exact (minimal _ (mem_filter.mpr ⟨um,uf⟩)).trans c

end LeafRadius
