/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Record patterns of uniformly permuted distinct priorities -/

@[expose] public section
namespace SeedRecords
open Finset Equiv

/-- **A suffix record strictly exceeds every priority to its right.**
The permutation assigns distinct priorities to the positions. In particular its last
position, if present, is always a record.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes a probabilistic
computation model. Defined here. -/
def record {n : Nat} (p : Perm (Fin n)) (i : Fin n) : Bool := decide (∀ j,i<j → p j<p i)

/-- **All joint constraints on record bits have an exact product count.**
At each position allow either, both or neither record status. The number of permutations
meeting all constraints is a product. At each position its factor counts one choice
if a record is allowed and one per later rank if a nonrecord is allowed. The individual
record bits are independent under uniform permutation priorities, with record chance
one divided by the suffix length. The empty permutation contributes the empty product.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies transitions chosen
by fair coins. Proved here. -/
theorem patterns (n : Nat) (allow : Fin n → Bool → Bool) :
    (univ.filter (fun p : Perm (Fin n) => ∀ i,allow i (record p i)=true)).card=
      ∏ i : Fin n,((if allow i true then 1 else 0)+(if allow i false then n-1-i.val else 0)) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp only [Finset.card_filter]
              cases h : allow 0 true <;> simp [record,Subsingleton.elim (α:=Fin 1) _ 0,h]
    | succ n =>
      let E := Perm.decomposeFin' (n:=n)
      let Q (j : Fin (n+2)) (p : Perm (Fin (n+1))) := E.symm (j,p)
      have zero (j p) : record (Q j p) 0=decide (j=Fin.last (n+1)) := by
        simp only [record,decide_eq_decide]; rw [Fin.forall_fin_succ]
        suffices (∀ i,(p i).castSucc<j) ↔ j=Fin.last (n+1) by simpa [Q,E] using this
        constructor
        · intro h; by_contra ne
          obtain ⟨v,eq⟩ := p.surjective (Fin.last n); have bad := h v; rw [eq] at bad
          have jne : j.val≠n+1 := fun e => ne (Fin.ext e)
          change n<j.val at bad; have := j.isLt; omega
        · rintro rfl v; exact Fin.castSucc_lt_last _
      have succ (j p) (i : Fin (n+1)) : record (Q j p) i.succ=record p i := by
        simp only [record,decide_eq_decide]; rw [Fin.forall_fin_succ]; simp [Q,E]
      let ok (p : Perm (Fin (n+1))) := ∀ i,allow i.succ (record p i)=true
      have factor (j : Fin (n+2)) (p : Perm (Fin (n+1))) :
          (if ∀ i,allow i (record (Q j p) i)=true then 1 else 0 : Nat)=
            (if allow 0 (decide (j=Fin.last (n+1))) then 1 else 0)*(if ok p then 1 else 0) := by
        simp only [Fin.forall_fin_succ,zero,succ,ok]; split_ifs <;> simp_all
      rw [card_filter,
        ←E.symm.sum_comp (fun p => if ∀ i,allow i (record p i)=true then (1:Nat) else 0),
        Fintype.sum_prod_type,Fin.prod_univ_succ]
      change (∑ j,∑ p,if ∀ i,allow i (record (Q j p) i)=true then (1:Nat) else 0)=_
      simp only [factor,←mul_sum,←sum_mul]
      have count := ih (fun i => allow i.succ); rw [card_filter] at count
      change (∑ p,if ok p then (1:Nat) else 0)=_ at count; rw [count]; apply congrArg₂ (·*·)
      · let last := Fin.last (n+1)
        have miss : (univ.filter (fun i : Fin (n+2) => i≠last)).card=n+1 := by
          rw [show univ.filter (fun i => i≠last)=univ.erase last by ext; simp]
          simp
        have once : (univ.filter (fun i : Fin (n+2) => i=last)).card=1 := by
          rw [show univ.filter (fun i => i=last)={last} by ext; simp]; simp
        change (∑ j : Fin (n+2),if allow 0 (decide (j=last)) then (1:Nat) else 0)=_
        have vals (j : Fin (n+2)) : (if allow 0 (decide (j=last)) then 1 else 0 : Nat)=
            if j=last then (if allow 0 true then 1 else 0)
            else (if allow 0 false then 1 else 0) := by
          by_cases e : j=last <;> simp [e]
        simp only [vals,sum_ite]; cases a : allow 0 true <;> cases b : allow 0 false <;>
          simp [once,miss]
      · apply prod_congr rfl; intro i _; simp

end SeedRecords
