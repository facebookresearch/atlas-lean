/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Minimum-cost membership audits of a named permutation -/

@[expose] public section
namespace PermAudit
open Finset

/-- **An audit confirms rows outside the free set and rules out selected off-diagonal cells.**
Columns are named by the rows assigned to them in the reference permutation. A
successful audit leaves no other permutation consistent with the observed replies.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies input queries. The
membership audit is local. Defined here. -/
def cert {n : Nat} (U : Finset (Fin n)) (no : Fin n → Fin n → Bool) :=
  ∀ p : Equiv.Perm (Fin n),(∀ i,i ∉ U → p i=i) → (∀ i,p i≠i → no i (p i)=false) → ∀ i,p i=i

/-- **A fixed confirmation set has a sharp quadratic residual price and a global price test.**
A true reference-cell query has the price of its row; any negative membership
query costs one. For $k$ unconfirmed rows the minimum additional bill is
$k(k-1)/2$. One orientation of all their off-diagonal pairs attains it. More
generally a candidate free set is globally least expensive if its prices lie
above a common cutoff, confirmed prices lie below it, and the cutoff is between
$k-1$ and $k$, inclusive. This accommodates ties and unequal confirmation costs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives decision trees. The
mixed-price audit result is local. Proved here. -/
theorem audit {n : Nat} (price : Fin n → ℚ) :
    let pairs := fun k : Nat => (k:ℚ)*(k-1)/2
    let anchor := fun (U : Finset (Fin n)) => ∑ i : Fin n,if i ∈ U then 0 else price i
    let bill := fun U (no : Fin n → Fin n → Bool) => anchor U+
      ∑ i : Fin n,∑ j : Fin n,if i < j then
        (if no i j then (1:ℚ) else 0)+(if no j i then 1 else 0) else 0
    let floor := fun U : Finset (Fin n) => anchor U+pairs U.card
    (∀ U,(∃ no,cert U no ∧ bill U no=floor U) ∧ ∀ no,cert U no → floor U≤bill U no) ∧
      (∀ U t,(U.card:ℚ)-1≤t → t≤U.card → (∀ i ∈ U,t≤price i) →
        (∀ i ∉ U,price i≤t) → ∀ V no,cert V no → floor U≤bill V no) := by
  classical
  intro pairs anchor bill floor
  let cost := fun (U : Finset (Fin n)) => ∑ i : Fin n,∑ j : Fin n,
    if i < j ∧ i ∈ U ∧ j ∈ U then (1:ℚ) else 0
  have count U : cost U=pairs U.card := by
    let f := fun (i j : Fin n) => if i < j ∧ i ∈ U ∧ j ∈ U then (1:ℚ) else 0
    have dbl : cost U+cost U=∑ i : Fin n,∑ j : Fin n,if i ∈ U ∧ j ∈ U ∧ i≠j then (1:ℚ) else 0 := by
      have swap : (∑ i,∑ j,f i j)=(∑ i,∑ j,f j i) := sum_comm
      calc
        _ = (∑ i,∑ j,f i j)+(∑ i,∑ j,f j i) := congrArg (cost U+·) swap
        _ = _ := by
          rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
          rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; dsimp [f]
          by_cases mi : i ∈ U <;> by_cases mj : j ∈ U <;>
            simp only [mi,mj,and_true,and_false,true_and,false_and,ite_false] <;>
            (try split_ifs) <;> first | omega | norm_num
    have inner i : (∑ j : Fin n,if i ∈ U ∧ j ∈ U ∧ i≠j then (1:ℚ) else 0)=
        if i ∈ U then (U.card:ℚ)-1 else 0 := by
      by_cases m : i ∈ U
      · have e : univ.filter (fun j => i ∈ U ∧ j ∈ U ∧ i≠j)=U.erase i := by
          ext; simp [m,ne_comm,and_comm]
        rw [←sum_filter,e]; simp [m,card_erase_of_mem m,Nat.cast_sub (card_pos.mpr ⟨i,m⟩)]
      · simp [m]
    simp_rw [inner] at dbl; rw [←sum_filter] at dbl; simp at dbl; dsimp [pairs]; linarith
  have attain U : (∃ no,cert U no ∧ bill U no=floor U) ∧ ∀ no,cert U no → floor U≤bill U no := by
    let no := fun (i j : Fin n) => decide (i<j ∧ i ∈ U ∧ j ∈ U)
    constructor
    · refine ⟨no,?_,?_⟩
      · intro p fixed miss i
        have under j : p j≤j := by
          by_contra! up; have m : j ∈ U := by by_contra h; exact up.ne (fixed j h).symm
          have pm : p j ∈ U := by by_contra h; exact up.ne (p.injective (fixed (p j) h)).symm
          have bad := miss j up.ne'; simp [no,m,pm,up] at bad
        by_contra e; have below := lt_of_le_of_ne (under i) e
        have strict := sum_lt_sum (f:=fun j : Fin n => (p j).val) (g:=fun j => j.val)
          (fun j (_ : j ∈ (univ : Finset (Fin n))) => show (p j).val≤j.val from under j)
          ⟨i,mem_univ _,show (p i).val < i.val from below⟩
        exact (ne_of_lt strict) (Equiv.sum_comp p (fun j : Fin n => j.val))
      · dsimp only [bill,floor]; rw [←count]; congr 1; apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _; dsimp [no]; split_ifs <;> simp_all; omega
    · intro banned ok
      have hit i j (lt : i<j) (mi : i ∈ U) (mj : j ∈ U) : banned i j=true ∨ banned j i=true := by
        by_contra! neither
        have e := ok (Equiv.swap i j) (by intro k out; simp [Equiv.swap_apply_def]; grind)
          (by
            intro k moved; by_cases ki : k=i <;> by_cases kj : k=j <;>
              simp_all [Equiv.swap_apply_def]) i
        exact lt.ne' (by simpa using e)
      dsimp only [bill,floor]; rw [←count]; apply add_le_add_right; apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _; split_ifs <;> first | linarith | grind
  refine ⟨attain,?_⟩; intro U t low hi strong weak V no certV
  apply le_trans _ ((attain V).2 no certV)
  have tags (S : Finset (Fin n)) : (∑ i : Fin n,if i ∈ S then t else 0)=S.card*t := by
    rw [←sum_filter]; simp
  have margin : anchor U+U.card*t≤anchor V+V.card*t := by
    rw [←tags,←tags]; dsimp only [anchor]; rw [←sum_add_distrib,←sum_add_distrib]; apply sum_le_sum
    intro i _; by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> simp_all
  dsimp [floor,pairs]; rcases lt_trichotomy U.card V.card with l|e|g
  · have le : (U.card:ℚ)+1≤V.card := by exact_mod_cast l
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr
      (by exact_mod_cast l.le : (U.card:ℚ)≤V.card)),
      mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (by exact_mod_cast l.le : (U.card:ℚ)≤V.card))]
  · rw [e] at margin ⊢; linarith
  · have le : (V.card:ℚ)+1≤U.card := by exact_mod_cast g
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr
      (by exact_mod_cast g.le : (V.card:ℚ)≤U.card)),
      mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr (by exact_mod_cast g.le : (V.card:ℚ)≤U.card))]

/-- **The common cutoff characterizes every globally optimal confirmation set.**
Allow rational prices, including ties. For an unconfirmed set of size $k$, there
must be some cutoff between $k-1$ and $k$ such that every free row has price at
least the cutoff and every confirmed row has price at most the cutoff. This is
necessary as well as sufficient; it covers empty and full free sets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies queries. The inverse
price characterization is local. Proved here. -/
theorem optimal {n : Nat} (price : Fin n → ℚ) (U : Finset (Fin n)) :
    let cost := fun (S : Finset (Fin n)) => (∑ j : Fin n,if j ∈ S then 0 else price j)+
      (S.card:ℚ)*(S.card-1 : ℚ)/2
    (∀ V,cost U≤cost V) ↔ ∃ t : ℚ,(U.card:ℚ)-1≤t ∧ t≤U.card ∧
      (∀ i ∈ U,t≤price i) ∧ ∀ i ∉ U,price i≤t := by
  classical
  intro cost
  have insertFee S (j : Fin n) (out : j ∉ S) : cost (insert j S)=cost S+S.card-price j := by
    have each i : (if i ∈ insert j S then (0:ℚ) else price i)+(if i=j then price j else 0)=
        (if i ∈ S then 0 else price i) := by by_cases ij : i=j <;> simp [ij,out]
    have e := sum_congr (s₁:=univ) rfl (fun i _ => each i)
    rw [sum_add_distrib] at e; simp only [sum_ite_eq',mem_univ,ite_true] at e
    dsimp [cost]; rw [card_insert_of_notMem out]; push_cast; linarith
  constructor
  · intro least; let M := insert ((U.card:ℚ)-1) ((univ \ U).image price)
    have ne : M.Nonempty := insert_nonempty ..
    have out j (m : j ∉ U) : price j≤U.card := by
      have v := least (insert j U); rw [insertFee U j m] at v; linarith
    have under i (m : i ∈ U) : cost U=cost (U.erase i)+(U.card:ℚ)-1-price i := by
      have e := insertFee (U.erase i) i (notMem_erase i U)
      rw [insert_erase m,card_erase_of_mem m,Nat.cast_sub (card_pos.mpr ⟨i,m⟩)] at e
      push_cast at e; linarith
    refine ⟨M.max' ne,le_max' _ _ (mem_insert_self ..),?_,?_,?_⟩
    · apply max'_le; intro v mv; rcases mem_insert.mp mv with rfl|h; · linarith
      obtain ⟨j,jm,rfl⟩ := mem_image.mp h; exact out j (mem_sdiff.mp jm).2
    · intro i mi; apply max'_le; intro v mv; rcases mem_insert.mp mv with rfl|h
      · linarith [under i mi,least (U.erase i)]
      · obtain ⟨j,jm,rfl⟩ := mem_image.mp h; have nj := (mem_sdiff.mp jm).2
        have swap := least (insert j (U.erase i))
        rw [insertFee _ _ (fun h => nj (mem_of_mem_erase h)),card_erase_of_mem mi,
          Nat.cast_sub (card_pos.mpr ⟨i,mi⟩)] at swap; push_cast at swap; linarith [under i mi]
    · intro j m
      exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,m⟩,rfl⟩))
  · rintro ⟨t,lo,hi,inc,exc⟩ V
    obtain ⟨no,valid,eq⟩ := ((audit price).1 V).1
    exact le_trans ((audit price).2 U t lo hi inc exc V no valid) eq.le

end PermAudit
