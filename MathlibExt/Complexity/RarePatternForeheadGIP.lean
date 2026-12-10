/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private abbrev Bits (n : ℕ) := Fin n → Bool
private def column {n k : ℕ} (rows : Fin k → Bits n) (i : Fin n) : Bits k := fun j => rows j i
private def count {n k : ℕ} (x y : Bits n) (rows : Fin k → Bits n) (w : Bits k) : ZMod 2 :=
  ∑ i, if x i && y i && decide (column rows i = w) then 1 else 0
private def atStep {k : ℕ} (b : Bits k) (t : ℕ) (j : Fin k) := if j.val < t then true else b j
private def correction {n k : ℕ} (b : Bits k) (j : Fin k) (x y : Bits n)
    (other : {l : Fin k // l ≠ j} → Bits n) : ZMod 2 :=
  if b j then 0 else
    ∑ i, if x i && y i && decide (∀ l, other l i = atStep b j.val l.val) then 1 else 0
private lemma step {n k} (x y : Bits n) (rows : Fin k → Bits n) (b : Bits k) (j : Fin k) :
    count x y rows (atStep b (j.val+1)) = count x y rows (atStep b j.val) +
      correction b j x y (fun l => rows l.val) := by
  classical
  have other (l : Fin k) (h : l ≠ j) : atStep b (j.val+1) l = atStep b j.val l := by
    have ne : l.val ≠ j.val := fun e => h (Fin.ext e)
    have iff : l.val < j.val+1 ↔ l.val < j.val := by omega
    simp only [atStep,iff]
  have atj : atStep b (j.val+1) j = true := by simp [atStep]
  have atj' : atStep b j.val j = b j := by simp [atStep]
  by_cases bj : b j
  · have eq : atStep b (j.val+1) = atStep b j.val := by funext l; by_cases h : l=j
                                                        · subst l; simp [atj,atj',bj]
                                                        · exact other l h
    simp [eq,correction,bj]
  · have bj' : b j = false := Bool.eq_false_iff.mpr bj
    simp only [count,correction,bj',Bool.false_eq_true,ite_false, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    let good := ∀ l : {l : Fin k // l ≠ j}, rows l.val i = atStep b j.val l.val
    have match0 : column rows i = atStep b j.val ↔ good ∧ rows j i = false := by
      constructor
      · intro e; exact ⟨fun l => congrFun e l.val,(congrFun e j).trans (atj'.trans bj')⟩
      · rintro ⟨h,v⟩; funext l; by_cases e : l=j
        · subst l; simpa only [column,atj',bj'] using v
        · exact h ⟨l,e⟩
    have match1 : column rows i = atStep b (j.val+1) ↔ good ∧ rows j i = true := by
      constructor
      · intro e; exact ⟨fun l => (congrFun e l.val).trans (other _ l.property),
          (congrFun e j).trans atj⟩
      · rintro ⟨h,v⟩; funext l; by_cases e : l=j
        · subst l; simpa only [column,atj] using v
        · exact (h ⟨l,e⟩).trans (other l e).symm
    change (if x i && y i && decide (column rows i = _) then _ else _) =
      (if x i && y i && decide (column rows i = _) then _ else _) +
        (if x i && y i && decide good then _ else _)
    simp only [match0,match1]; by_cases g : good <;> cases a : x i <;> cases c : y i <;>
      cases h : rows j i <;> norm_num [g,a,c,h,show (1:ZMod 2)+1=0 by decide]

/-- **A rare-pattern protocol for generalized inner product.** Split a Boolean matrix with
$n$ columns into two named rows and $k$ further rows. Each of the $k+2$ players sees every
row except their own. The output bit is the parity of the number of all-one columns. From
the further rows the first two players can choose the same $k$-bit pattern occurring in at
most $n/2^k$ columns. Announce that pattern. The second player sends the first row's bits on
its occurrences; the first player combines them with the second row and sends one parity.
Each remaining player sends one correction bit computed from the pattern and visible rows.
Adding these parities yields the output. The communication is at most $2k+1+\lfloor n/2^k\rfloor$
bits; no bits describing column addresses are needed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Exercise 4.1, p. 59. -/
theorem rare_pattern_forehead_protocol (n k : ℕ) :
    ∃ (pick : (Fin k → Fin n → Bool) → Fin k → Bool)
      (adjust : (Fin k → Bool) → (j : Fin k) → (Fin n → Bool) → (Fin n → Bool) →
        ({l : Fin k // l ≠ j} → Fin n → Bool) → ZMod 2),
      ∀ (x y : Fin n → Bool) (z : Fin k → Fin n → Bool),
        let I := univ.filter fun i => (fun j => z j i) = pick z
        I.card ≤ n / 2 ^ k ∧
        (∑ i, if x i && y i && decide (∀ j, z j i = true) then (1:ZMod 2) else 0) =
          (∑ i ∈ I, if x i && y i then 1 else 0) +
            ∑ j, adjust (pick z) j x y (fun l => z l.val) := by
  classical
  have rare (z : Fin k → Bits n) : ∃ b, (univ.filter (fun i => column z i = b)).card ≤ n/2^k := by
    obtain ⟨b,_,mn⟩ := (univ : Finset (Bits k)).exists_min_image
      (fun b => (univ.filter (fun i => column z i=b)).card) univ_nonempty
    refine ⟨b,(Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr ?_⟩
    have le := sum_le_sum (s := univ) (fun w _ => mn w (mem_univ _))
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul,Bits] at le
    have sum := sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin n)) (univ : Finset (Bits k)) (column z)
    simpa [Nat.mul_comm,sum,Bits] using le
  choose pick hp using rare; refine ⟨pick,correction,?_⟩; intro x y z I
  refine ⟨hp z,?_⟩; let b := pick z
  let h (j : Fin k) := correction b j x y (fun l => z l.val)
  have go (t : ℕ) (ht : t ≤ k) : count x y z (atStep b t) = count x y z b +
      ∑ j : Fin k with j.val < t, h j := by
    induction t with
    | zero => simp [show atStep b 0 = b by funext i; simp [atStep]]
    | succ t ih =>
      let j : Fin k := ⟨t,by omega⟩
      have eq : univ.filter (fun i : Fin k => i.val < t+1) =
          insert j (univ.filter fun i => i.val<t) := by
        ext i; simp [j,Fin.ext_iff]; omega
      rw [step x y z b j,ih (by omega),eq,sum_insert (by simp [j])]; dsimp only [h]; ring
  have last := go k le_rfl
  have all (i) : column z i = atStep b k ↔ ∀ j, z j i = true := by simp [funext_iff,column,atStep]
  have base : count x y z b = ∑ i ∈ I, if x i && y i then 1 else 0 := by
    rw [show I = univ.filter (fun i => column z i=b) from rfl,sum_filter]; dsimp [count]
    apply sum_congr rfl; intro i _; by_cases e : column z i=b <;> simp [e]
  rw [base] at last; simpa [count,all,h,b] using last

end MathlibExt.Computability.CommunicationComplexity
