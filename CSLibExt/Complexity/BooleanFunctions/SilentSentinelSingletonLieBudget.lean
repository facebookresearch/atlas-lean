/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Singleton questions with an unqueryable default -/

@[expose] public section
namespace SilentSearch
open Finset

/-- **A credit is one plus the remaining lie allowance; zero means already ruled out.**
An ordinary candidate can be named; the silent candidate never answers yes
truthfully. Stopping is legal when at most one candidate survives.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies Boolean queries. The
residual singleton policy is local. Defined here. -/
def win {I : Type*} [DecidableEq I] : Nat → Nat → (I → Nat) → Prop
  | k,s,w => let done := (∀ i,w i=0) ∨ (s=0 ∧ ∃ i,∀ j,j≠i → w j=0)
             match k with
             | 0 => done
             | k+1 => done ∨ ∃ i,win k s (fun j => if j=i then w j-1 else w j) ∧
                 win k (s-1) (fun j => if j=i then w j else w j-1)

/-- **Adaptive singleton search pays the silent candidate's allowance once, not once per name.**
There is a nonempty finite list of ordinary names. Allow $r_i$ false replies if
ordinary name $i$ is true and $h$ false replies if none is true. A query can
only ask equality to one ordinary name. The exact worst adaptive depth is
$h+\sum_i(r_i+1)$. A fixed list instead needs at least $r_i+h+1$ probes of
every name separately, and these counts suffice. In particular additional lies
for the silent candidate need not be prepaid against every rival adaptively.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives binary decision trees.
The exact restricted-menu separation is local. Proved here. -/
theorem depth {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (r : I → Nat) (h : Nat) :
    (∀ d,win d (h+1) (fun i => r i+1) ↔ h+(∑ i,(r i+1))≤d) ∧
      (∀ t : I → Nat,
        let lies := fun (y : I → Nat) (z : Option I) => match z with
          | none => ∑ j,y j | some i => (∑ j ∈ univ.erase i,y j)+(t i-y i)
        let limit := fun z : Option I => z.elim h r
        (∀ y,(∀ j,y j≤t j) → ∀ a b,lies y a≤limit a → lies y b≤limit b → a=b) ↔
          ∀ i,r i+h+1≤t i) := by
  classical
  let done := fun s (w : I → Nat) => (∀ i,w i=0) ∨ (s=0 ∧ ∃ i,∀ j,j≠i → w j=0)
  have upper d s (w : I → Nat) (bd : s+(∑ i,w i)≤d+1) : win d s w := by
    induction d generalizing s w with
    | zero =>
      by_cases empty : ∀ i,w i=0; · exact Or.inl empty
      obtain ⟨i,live⟩ := Classical.not_forall.mp empty
      have split := sum_erase_add univ w (mem_univ i)
      refine Or.inr ⟨by omega,i,?_⟩; intro j ne
      have le := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩)
      omega
    | succ d ih =>
      by_cases end' : done s w; · exact Or.inl end'
      right; have exists' : ∃ i,0 < w i := by
        by_contra! e; exact end' (Or.inl (by intro i; have := e i; omega))
      obtain ⟨i,live⟩ := exists'; refine ⟨i,ih _ _ ?_,ih _ _ ?_⟩
      · have strict := sum_lt_sum (s:=univ) (f:=fun j => if j=i then w j-1 else w j) (g:=w)
          (fun j _ => by split_ifs <;> omega) ⟨i,mem_univ _,by simp; omega⟩; omega
      · by_cases pos : 0 < s
        · have le := sum_le_sum (s:=univ) (f:=fun j => if j=i then w j else w j-1) (g:=w)
            (fun j _ => by split_ifs <;> omega); omega
        · have other : ∃ j,j≠i ∧ 0 < w j := by
            by_contra! no; exact end' (Or.inr ⟨by omega,i,fun j m => by have := no j m; omega⟩)
          obtain ⟨j,ne,yes⟩ := other
          have strict := sum_lt_sum (s:=univ) (f:=fun j => if j=i then w j else w j-1) (g:=w)
            (fun j _ => by split_ifs <;> omega) ⟨j,mem_univ _,by simp [ne]; omega⟩; omega
  have still s (w : I → Nat) (pos : 0<s) (live : ∃ i,0<w i) : ¬done s w := by
    rintro (e|⟨z,_⟩)
    · obtain ⟨i,h⟩ := live; have t := e i; omega
    · omega
  have lower d s (w : I → Nat) (pos : 0<s) (live : ∃ i,0<w i) (ok : win d s w) :
      s+(∑ i,w i)≤d+1 := by
    induction d generalizing s w with
    | zero => exact False.elim (still _ _ pos live ok)
    | succ d ih =>
      obtain ⟨i,neg,yes⟩ := ok.resolve_left (still _ _ pos live)
      let v := fun j => if j=i then w j-1 else w j; let u := fun j => if j=i then w j else w j-1
      have balance : (∑ j,w j)≤(∑ j,v j)+1 := by
        rw [←sum_erase_add _ w (mem_univ i),←sum_erase_add _ v (mem_univ i)]
        have e : (∑ j ∈ univ.erase i,v j)=∑ j ∈ univ.erase i,w j :=
          sum_congr rfl (fun j m => by simp [v,(mem_erase.mp m).1]); rw [e]; simp [v]; omega
      by_cases more : ∃ j,0 < v j
      · have x := ih _ _ pos more neg; omega
      · push Not at more
        have others j (ne : j≠i) : w j=0 := by have t := more j; simp [v,ne] at t; omega
        have total : (∑ j,w j)=w i := sum_eq_single i (fun j _ => others j) (by simp)
        have one : w i=1 := by obtain ⟨j,m⟩ := live; have l := more i; simp [v] at l
                               by_cases j=i <;> simp_all; omega
        by_cases s1 : 1 < s
        · have yesLive : ∃ j,0 < u j := ⟨i,by simp [u,one]⟩
          have x := ih _ _ (by omega : 0<s-1) yesLive yes
          have le := single_le_sum (s:=univ) (f:=u) (fun j _ => Nat.zero_le _) (mem_univ i)
          have ui : u i=1 := by simp [u,one]
          rw [ui] at le; omega
        · omega
  constructor
  · intro d; constructor
    · intro ok
      have b := lower d (h+1) (fun i => r i+1) (by omega) ⟨Classical.arbitrary I,by omega⟩ ok
      omega
    · intro b; apply upper; omega
  · intro t lies limit; constructor
    · intro dec i; let y := fun j => if j=i then t i-r i else 0
      have valid j : y j≤t j := by by_cases e : j=i <;> simp [y,e]
      by_contra! few; have eq := dec y valid none (some i)
        (by dsimp [lies,limit,y]; simp; omega) (by dsimp [lies,limit,y]; simp; omega)
      cases eq
    · intro safe y bounds a b ha hb
      have each j : y j≤∑ i,y i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
      have other i j (ne : j≠i) : y j≤∑ k ∈ univ.erase i,y k :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩)
      cases a with
      | none => cases b with
        | none => rfl
        | some j =>
          dsimp [lies,limit] at ha hb; have := each j; have := safe j; have := bounds j; omega
      | some i => cases b with
        | none =>
          dsimp [lies,limit] at ha hb; have := each i; have := safe i; have := bounds i; omega
        | some j => by_contra! ne; have ij : i≠j := fun e => ne (congrArg some e)
                    dsimp [lies,limit] at ha hb; have := other _ _ ij; have := other _ _ ij.symm
                    have := safe i; have := safe j; have := bounds i; have := bounds j; omega

end SilentSearch
