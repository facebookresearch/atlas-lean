/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private def capped {X Y : Type*} (P : Protocol X Y) (a b : ℕ) :=
  P.leaves.filter fun t => t.count false ≤ a ∧ t.count true ≤ b
private lemma forkCount (L R : Finset (List Bool)) (a b : ℕ) :
    ((L.map ⟨List.cons false,List.cons_injective⟩ ∪
      R.map ⟨List.cons true,List.cons_injective⟩).filter
      (fun t => t.count false ≤ a ∧ t.count true ≤ b)).card =
      (if a=0 then 0 else (L.filter (fun t => t.count false ≤ a-1 ∧ t.count true ≤ b)).card) +
      (if b=0 then 0 else (R.filter (fun t => t.count false ≤ a ∧ t.count true ≤ b-1)).card) := by
  classical
  let pref (c : Bool) : List Bool ↪ List Bool := ⟨List.cons c,List.cons_injective⟩
  let ok (t : List Bool) := t.count false ≤ a ∧ t.count true ≤ b
  have dis : Disjoint ((L.map (pref false)).filter ok) ((R.map (pref true)).filter ok) := by
    apply disjoint_left.mpr; intro t hl hr
    obtain ⟨l,_,rfl⟩ := mem_map.mp (mem_filter.mp hl).1
    obtain ⟨r,_,v⟩ := mem_map.mp (mem_filter.mp hr).1
    exact Bool.noConfusion (List.cons.inj v).1
  change (((L.map (pref false) ∪ R.map (pref true)).filter ok).card) = _
  rw [filter_union,card_union_of_disjoint dis]
  have filt (T : Finset (List Bool)) (c : Bool) : (T.map (pref c)).filter ok =
      (T.filter (fun t => ok (c::t))).map (pref c) := by rw [filter_map]; rfl
  rw [filt,filt,card_map,card_map]; dsimp only [ok]
  cases a <;> cases b <;> simp
private lemma pascal (u v : ℕ) : (u+1+(v+1)).choose (v+1) =
    (u+(v+1)).choose (v+1) + (u+1+v).choose v := by
  rw [show u+1+(v+1) = (u+v+1)+1 by omega,Nat.choose_succ_succ',Nat.add_comm ((u+v+1).choose v)]
  congr 2; omega
private def stopTree : ℕ → ℕ → Protocol Unit Unit
  | 0,_ | _,0 => .output true
  | a+1,b+1 => .alice (fun _ => false) (stopTree a (b+1)) (stopTree (a+1) b)
  termination_by a b => a+b

/-- **Terminal transcript count with separate bit budgets.**
For any deterministic binary two-party protocol on arbitrary input types, count the terminal
paths with at most $a$ zero messages and $b$ one messages, for natural budgets $a,b$. There
are at most $\binom{a+b}{b}$ such paths; the count concerns the protocol tree and includes
paths that no input follows. A binary protocol tree attains the bound for each pair of
budgets. Thus when every run obeys the budgets, the same bound applies to the number of
different transcripts that can actually occur.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, proof of Theorem 2.13, pp. 37–38.
This gives the exact combinatorial bound used in counting rank-decreasing branches; it is
not a proof of the full communication upper bound for low-rank matrices. -/
theorem protocol_bit_budget_leaves {X Y : Type*} (P : Protocol X Y) (a b : ℕ) :
    (P.leaves.filter (fun t => t.count false ≤ a ∧ t.count true ≤ b)).card ≤ (a+b).choose b ∧
      ∃ Q : Protocol Unit Unit, Q.leaves.card = (a+b).choose b ∧
        ∀ t ∈ Q.leaves, t.count false ≤ a ∧ t.count true ≤ b := by
  classical
  have upper (p : Protocol X Y) (u v : ℕ) : (capped p u v).card ≤ (u+v).choose v := by
    induction p generalizing u v with
    | output c =>
      have yes : ([] : List Bool).count false ≤ u ∧ ([] : List Bool).count true ≤ v := by simp
      simpa only [capped,Protocol.leaves,filter_singleton,ite_eq_left yes,card_singleton] using
        (Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (show v ≤ u+v by omega)).ne')
    | alice f l r hl hr | bob f l r hl hr =>
      dsimp only [capped,Protocol.leaves]; rw [forkCount]
      cases u <;> cases v
      · simp
      · simpa [capped] using hr 0 _
      · simpa [capped] using hl _ 0
      · rename_i u v
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        rw [pascal]; exact Nat.add_le_add (hl _ _) (hr _ _)
  refine ⟨upper P a b,stopTree a b,?_⟩
  let rec sharp (u v : ℕ) : (stopTree u v).leaves.card = (u+v).choose v ∧
      ∀ t ∈ (stopTree u v).leaves, t.count false ≤ u ∧ t.count true ≤ v := by
    match u,v with
    | 0,v => simp [stopTree,Protocol.leaves]
    | u+1,0 => simp [stopTree,Protocol.leaves]
    | u+1,v+1 =>
      obtain ⟨el,al⟩ := sharp u (v+1); obtain ⟨er,ar⟩ := sharp (u+1) v
      have all t (ht : t ∈ (stopTree (u+1) (v+1)).leaves) :
          t.count false ≤ u+1 ∧ t.count true ≤ v+1 := by
        rw [stopTree,Protocol.leaves] at ht
        rcases mem_union.mp ht with h|h
        · obtain ⟨l,hl,rfl⟩ := mem_map.mp h; simpa [List.count_cons] using al l hl
        · obtain ⟨r,hr,rfl⟩ := mem_map.mp h; simpa [List.count_cons] using ar r hr
      refine ⟨?_,all⟩
      have ll := filter_true_of_mem al; have rr := filter_true_of_mem ar
      rw [← filter_true_of_mem all,stopTree,Protocol.leaves,forkCount]; simp only [Nat.succ_ne_zero,
        ite_false,Nat.add_one_sub_one,ll,rr,el,er]; exact (pascal u v).symm
    termination_by u+v
  exact sharp a b

end MathlibExt.Computability.CommunicationComplexity
