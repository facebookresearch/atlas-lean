/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Verdict changes on translates of a reflected binary scan -/

@[expose] public section
namespace SeedFlip
open Finset

/-- **A one-coordinate flip permutes the Boolean seeds and is its own inverse.**
The other input bits stay fixed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, random tape enumeration, p. 117; Chapter 11, Boolean coordinates, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes Boolean coordinate
observations. Defined here. -/
def flip {I : Type*} [DecidableEq I] (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j=i then !(x j) else x j
  invFun x j := if j=i then !(x j) else x j
  left_inv x := by funext j; by_cases e : j=i <;> simp [e]
  right_inv x := by funext j; by_cases e : j=i <;> simp [e]

/-- **A flip schedule visits its initial seed and each successive one-bit modification.**
The first and last seeds are both included. A repeated coordinate is allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, random tape enumeration, p. 117; Chapter 11, Boolean coordinates, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite Boolean random
tapes. Defined here. -/
def visits {I : Type*} [DecidableEq I] (x : I → Bool) : List I → List (I → Bool)
  | [] => [x] | i::s => x::visits (flip i x) s

/-- **Switches count adjacent visits where the Boolean verdict changes.**
This charges neither the initial verdict nor any transition that leaves its value unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, random tape enumeration, p. 117; Chapter 11, Boolean coordinates, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes deterministic
verdicts at a fixed random tape. Defined here. -/
def switches {I : Type*} [DecidableEq I] (f : (I → Bool) → Bool) (x : I → Bool) : List I → Nat
  | [] => 0 | i::s => (decide (f x≠f (flip i x))).toNat+switches f (flip i x) s

/-- **The reflected schedule scans the lower coordinates on either side of one leading flip.**
With distinct coordinates this produces the binary reflected Gray traversal of their subcube.
The empty coordinate list makes no move.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, random tape enumeration, p. 117; Chapter 11, Boolean coordinates, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the finite-bit
enumeration setting. Defined here. -/
def gray {I : Type*} : List I → List I
  | [] => [] | i::s => gray s++i::gray s

/-- **The reflected direction weight doubles the contribution of every trailing coordinate.**
The first listed direction has weight one, the second weight two and so on. An occurrence
receives its position's weight even if the direction list has repetitions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, random tape enumeration, p. 117; Chapter 11, Boolean coordinates, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes individual Boolean
coordinates. Defined here. -/
def weighted {I : Type*} (cost : I → Nat) : List I → Nat
  | [] => 0 | i::s => cost i+2*weighted cost s

/-- **All translated scans charge each flip direction its exact number of sensitive seeds.**
For an arbitrary schedule, sum the changes over every starting seed. This equals the sum
of the individual direction charges. For a reflected scan those charges have the stated
powers-of-two weights. Distinct listed coordinates visit each seed agreeing outside them
exactly once, including all seeds when the list names every coordinate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, random tape enumeration, p. 117; Chapter 11, Boolean coordinates, p. 211,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes finite random
tapes and Boolean tests. Proved here. -/
theorem scan {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) (s : List I) :
    let c := fun i => (univ.filter (fun x => f x≠f (flip i x))).card
    (∑ x,switches f x s)=(s.map c).sum ∧ (∑ x,switches f x (gray s))=weighted c s ∧
    (s.Nodup → ∀ x,(visits x (gray s)).Nodup ∧ ∀ y,y ∈ visits x (gray s) ↔ ∀ i ∉ s,y i=x i) := by
  classical
  intro c
  have all (w : List I) : (∑ x,switches f x w)=(w.map c).sum := by
    induction w with
    | nil => simp [switches]
    | cons i w ih => simp only [switches,sum_add_distrib,List.map_cons,List.sum_cons]
                     rw [Equiv.sum_comp (flip i) (fun x => switches f x w),←ih]; congr 1
                     change _=(univ.filter (fun x => f x≠f (flip i x))).card
                     calc _ = ∑ x,if f x≠f (flip i x) then (1:Nat) else 0 := by
                            apply sum_congr rfl; intro x _
                            by_cases e : f x=f (flip i x) <;> simp [e]
                          _ = _ := by simp only [Finset.sum_boole,Nat.cast_id]
  have weights (w : List I) : ((gray w).map c).sum=weighted c w := by
    induction w with | nil => rfl | cons i w ih => simp [gray,weighted,ih]; omega
  refine ⟨all s,(all _).trans (weights s),?_⟩
  let dest (x : I → Bool) (w : List I) := w.foldl (fun z i => flip i z) x
  have append (x : I → Bool) (u v : List I) (i : I) : visits x (u++i::v)=
      visits x u++visits (flip i (dest x u)) v := by
    induction u generalizing x with | nil => rfl | cons b u ih => simp [visits,ih,dest]
  have outside (u : List I) (x : I → Bool) (j : I) (h : j ∉ u) : dest x u j=x j := by
    induction u generalizing x with
    | nil => rfl
    | cons i u ih =>
      have ne : j≠i := by grind
      exact (ih (flip i x) (by grind)).trans (by simp [flip,ne])
  have useGray (w : List I) (i : I) : i ∈ gray w ↔ i ∈ w := by
    induction w with | nil => simp [gray] | cons j w ih => simp [gray,ih]; tauto
  intro nd; induction s with
  | nil =>
    intro x; constructor
    · simp [visits,gray]
    · intro y; simpa only [gray,visits,List.mem_singleton,List.not_mem_nil,
        not_false_eq_true,forall_const]
        using (show y=x ↔ ∀ i,y i=x i from ⟨fun h i => congrFun h i,fun h => funext h⟩)
  | cons i w ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd; intro x
    let y := flip i (dest x (gray w))
    have atI : y i= !(x i) := by simp [y,flip,outside,useGray,fresh]
    have other (j) (fj : j ∉ w) (ne : j≠i) : y j=x j := by simp [y,flip,ne,outside,useGray,fj]
    rw [gray,append]; change (visits x (gray w)++visits y (gray w)).Nodup ∧ _
    obtain ⟨nx,mx⟩ := ih nd x; obtain ⟨ny,my⟩ := ih nd y
    constructor
    · rw [List.nodup_append]; refine ⟨nx,ny,?_⟩; intro a ha b hb eq
      subst b; have ax := (mx a).1 ha i fresh; have ay := (my a).1 hb i fresh
      rw [atI] at ay; cases h : x i <;> simp_all
    · intro z; change z ∈ visits x (gray w)++visits y (gray w) ↔ _
      rw [List.mem_append,mx,my]; constructor
      · rintro (h|h) j miss
        · exact h j (by grind)
        · exact (h j (by grind)).trans (other j (by grind) (by grind))
      · intro h; by_cases eq : z i=x i
        · left; intro j fj; by_cases same : j=i <;> grind
        · right; intro j fj; by_cases same : j=i
          · subst j; rw [atI]; cases a : z i <;> cases b : x i <;> simp_all
          · rw [other j fj same]; exact h j (by grind)

end SeedFlip
