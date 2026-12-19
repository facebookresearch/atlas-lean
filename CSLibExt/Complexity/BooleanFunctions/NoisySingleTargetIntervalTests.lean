/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Binary interval tests with erroneous replies -/

@[expose] public section
namespace IntervalTests
open Finset

/-- **A target answers an interval test by membership in the half-open pool.**
The rows may repeat, but their answers occupy different coordinates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean observations.
The interval pools are local. Defined here. -/
def answer {J : Type*} (L R : J → Nat) (x : Nat) (j : J) := decide (L j ≤ x ∧ x < R j)

/-- **Two targets are distinguishable if their allowed error balls do not meet.**
Replies are vectors, and changing any one answer costs one regardless of its value.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies binary queries. The
error budget is specified here. Defined here. -/
def Robust {J : Type*} [Fintype J] (n t : Nat) (L R : J → Nat) :=
  ∀ x < n, ∀ y < n, ∀ z : J → Bool,
    (univ.filter (fun j => answer L R x j≠z j)).card ≤ t →
    (univ.filter (fun j => answer L R y j≠z j)).card ≤ t → x=y

private theorem criterion {J : Type*} [Fintype J] (n t : Nat) (L R : J → Nat) : Robust n t L R ↔
    ∀ x < n,∀ y < n,x≠y → 2*t<(univ.filter (fun j => answer L R x j≠answer L R y j)).card := by
  classical
  let d (u v : J → Bool) := univ.filter (fun i => u i≠v i)
  have mid (u v : J → Bool) : (∃ z,(d u z).card ≤ t ∧ (d v z).card ≤ t) ↔ (d u v).card ≤ 2*t := by
    constructor
    · rintro ⟨z,a,b⟩; have sub : d u v ⊆ d u z ∪ d v z := by
        intro i im; have ne := (mem_filter.mp im).2; by_cases e : u i=z i
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun f => ne (e.trans f.symm)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      have k := (card_le_card sub).trans (card_union_le ..); omega
    · intro a; let D := d u v; obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (min_le_left D.card t)
      let z (i) := if i ∈ S then v i else u i
      have l : d u z=S := by
        ext i; by_cases m : i ∈ S
        · simpa [d,z,m] using (mem_filter.mp (sub m)).2
        · simp [d,z,m]
      have r : d v z=D \ S := by ext i; by_cases m : i ∈ S <;> simp [d,z,D,m,ne_comm]
      refine ⟨z,by rw [l,sz]; exact min_le_right ..,?_⟩
      rw [r,card_sdiff_of_subset sub,sz]; change D.card ≤ 2*t at a; omega
  constructor
  · intro h x xn y yn ne; by_contra! a; obtain ⟨z,l,r⟩ := (mid ..).2 a; exact ne (h x xn y yn z l r)
  · intro h x xn y yn z a b; by_contra ne; have lt := h x xn y yn ne
    have le := (mid (answer L R x) (answer L R y)).1 ⟨z,a,b⟩; exact (not_le_of_gt lt) le

/-- **Exactly $m(2t+1)$ interval tests suffice and are necessary for $2m$ ordered targets.**
There is exactly one target, the test family is fixed before receiving any answers,
and at most $t$ answers can be altered adversarially. The lower bound allows any
contiguous intervals and arbitrary repetition. It is attained using equal-length
intervals followed by repetitions. The number of targets is positive and even.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary query problems.
The sharp interval bound is local. Proved here. -/
theorem minimum (m t : Nat) (positive : 0 < m) :
    let n := 2*m; let d := 2*t+1
    (∀ {J : Type} [Fintype J] (L R : J → Nat),(∀ j,L j ≤ R j ∧ R j ≤ n) →
      Robust n t L R → m*d ≤ Fintype.card J) ∧
    ∃ L R : Fin m × Fin d → Nat,(∀ j,L j ≤ R j ∧ R j ≤ n) ∧ Robust n t L R := by
  classical
  intro n d
  let prev (i : Nat) := if i=0 then n-1 else i-1
  constructor
  · intro J _ L R bounds robust
    let changed (i : Nat) (j : J) := answer L R i j≠answer L R (prev i) j
    have row (j : J) : ((range n).filter (fun i => changed i j)).card ≤ 2 := by
      let end' (a) := if a=n then 0 else a
      have sub : (range n).filter (fun i => changed i j) ⊆ {end' (L j),end' (R j)} := by
        intro i im; obtain ⟨lim,ne⟩ := mem_filter.mp im; have := mem_range.mp lim; have := bounds j
        have cut : ¬((L j ≤ i ∧ i < R j) ↔ (L j ≤ prev i ∧ prev i < R j)) :=
          fun h => ne (decide_eq_decide.mpr h)
        simp only [mem_insert,mem_singleton]; by_contra! missing
        obtain ⟨ml,mr⟩ := missing; dsimp only [end'] at ml mr
        by_cases iz : i=0
        · subst i; have ln : L j≠n := by intro e; simp [e] at ml
          have rn : R j≠n := by intro e; simp [e] at mr
          rw [ite_eq_right ln] at ml; have b := bounds j
          apply cut; dsimp [prev]; constructor <;> intro h <;> omega
        · have l : i≠L j := by intro e; subst i; split_ifs at ml <;> omega
          have r : i≠R j := by intro e; subst i; split_ifs at mr <;> omega
          apply cut; dsimp only [prev]; rw [ite_eq_right iz]; omega
      exact (card_le_card sub).trans (by apply le_trans (card_insert_le ..); simp)
    have col (i) (im : i ∈ range n) : d≤(univ.filter (changed i)).card := by
      have lt := mem_range.mp im; apply (criterion ..).1 robust i lt (prev i)
      · dsimp [prev,n] at *; split_ifs <;> omega
      · dsimp [prev,n] at *; split_ifs <;> omega
    have a := sum_le_sum (s:=range n) col; simp only [sum_const,card_range,smul_eq_mul] at a
    have b := sum_le_sum (s:=(univ : Finset J)) (fun j _ => row j)
    have eq : (∑ i ∈ range n,(univ.filter (changed i)).card)=
        ∑ j : J,((range n).filter (fun i => changed i j)).card := by
      simp only [card_filter]; rw [sum_comm]
    rw [eq] at a; simp only [sum_const,card_univ,smul_eq_mul] at b; dsimp [n,d] at *; nlinarith
  · let L (j : Fin m × Fin d) := j.1.val; let R (j : Fin m × Fin d) := j.1.val+m
    refine ⟨L,R,fun j => ⟨by dsimp [L,R]; omega,by dsimp [R,n]; have := j.1.isLt; omega⟩,
      (criterion ..).2 ?_⟩
    have find (x y) (lt : x < y) (yn : y < n) : ∃ j : Fin m,
        (j.val ≤ x ∧ x < j.val+m) ≠ (j.val ≤ y ∧ y < j.val+m) := by
      dsimp [n] at yn; by_cases lo : y < m
      · exact ⟨⟨y,lo⟩,by simp [lt.not_ge,positive]⟩
      · by_cases mixed : x < m
        · exact ⟨⟨0,positive⟩,by simp [mixed,lo]⟩
        · have idx : x+1-m < m := by omega
          exact ⟨⟨x+1-m,idx⟩,fun eq => by
            have h : x+1-m ≤ x ∧ x < x+1-m+m := by omega
            have z : x+1-m ≤ y ∧ y < x+1-m+m := eq ▸ h; omega⟩
    intro i il j jl ne
    obtain ⟨k,split⟩ : ∃ k : Fin m,(k.val ≤ i ∧ i < k.val+m) ≠ (k.val ≤ j ∧ j < k.val+m) := by
      rcases lt_or_gt_of_ne ne with lt|gt; · exact find _ _ lt jl
      obtain ⟨k,h⟩ := find _ _ gt il; exact ⟨k,h.symm⟩
    let J := ({k} : Finset (Fin m)) ×ˢ (univ : Finset (Fin d))
    have sub : J ⊆ univ.filter (fun a => answer L R i a≠answer L R j a) := by
      rintro ⟨u,v⟩ h; obtain ⟨um,_⟩ := mem_product.mp h; obtain rfl := mem_singleton.mp um
      exact mem_filter.mpr ⟨mem_univ _,fun h => split (propext (decide_eq_decide.mp h))⟩
    have z := card_le_card sub; simpa [J,d] using z

end IntervalTests
