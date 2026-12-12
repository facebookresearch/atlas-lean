/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **A fixed number of sign edits gives an exact discrete spectrum of variances.**
Start with $a$ positive labels on $N>0$ equally likely points and flip exactly $k$ labels.
The possible new counts are $s=a-j+(k-j)$ with $j\le a$, $j\le k$, and $k-j\le N-a$.
Each occurs, and the possible variances are precisely $4s(N-s)/N^2$ at those counts.
For an empty edit the formula is four times the product of the distances to the constant signs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.16, p. 37, asks for the variance in terms of the two
distances to constant sign functions. The exact set of variances at a fixed edit count for a
uniform finite sign table and its attainable positive-count parametrization are proved here. -/
theorem hamming_edit_variance_spectrum {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Finset I) (k : ℕ) :
    let N := Fintype.card I
    let var := fun (P : Finset I) =>
      let f := fun i => if i∈P then (1:ℝ) else -1
      let m := (∑ i,f i)/N
      (∑ i,(f i-m)^2)/N
    let val := fun s : ℕ => 4*(s:ℝ)*((N:ℝ)-s)/(N:ℝ)^2
    (∀ P : Finset I,var P=val P.card) ∧
      {v : ℝ | ∃ E : Finset I,E.card=k ∧ v=var ((A \ E) ∪ (E \ A))}=
        {v | ∃ j : ℕ,j ≤ A.card ∧ j ≤ k ∧ k-j ≤ N-A.card ∧ v=val (A.card-j+(k-j))} := by
  classical
  intro N var val
  have pos : 0<(N:ℝ) := by dsimp only [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card I)
  have form P : var P=val P.card := by
    let f := fun i => if i∈P then (1:ℝ) else -1
    let m := (∑ i,f i)/(N:ℝ)
    have avg : (∑ i,f i)=2*(P.card:ℝ)-N := by
      dsimp only [f]; rw [sum_ite]; simp [filter_not,card_sdiff_of_subset,P.card_le_univ,N]
      ring
    have eq i : (f i-m)^2=1-f i*(2*m)+m^2 := by dsimp only [f]; split_ifs <;> ring
    change (∑ i,(f i-m)^2)/(N:ℝ)=_
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,←sum_mul,avg,sum_const,nsmul_eq_mul,card_univ]
    dsimp only [val,m]; rw [avg]; dsimp only [N] at *; field_simp; ring
  refine ⟨form,?_⟩; ext v; constructor
  · rintro ⟨E,he,rfl⟩; let j := (A∩E).card
    have r := card_sdiff_add_card_inter A E; have s := card_sdiff_add_card_inter E A
    rw [inter_comm E A] at s
    have u := card_le_card (show E \ A ⊆ (univ \ A) by
      intro i hi; exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at u
    have dj : Disjoint (A \ E) (E \ A) := disjoint_left.mpr (by
      intro i h h'; exact (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)
    refine ⟨j,?_,?_,?_,?_⟩ <;> dsimp only [j,N] at *
    · omega
    · omega
    · omega
    · rw [form,card_union_of_disjoint dj]; congr 1; omega
  · rintro ⟨j,ha,hk,hn,rfl⟩
    obtain ⟨B,hB,cb⟩ := exists_subset_card_eq ha
    obtain ⟨C,hC,cc⟩ := exists_subset_card_eq (s := univ \ A) (n := k-j) (by
      simpa [card_sdiff_of_subset (subset_univ A),N] using hn)
    have dj : Disjoint B C := disjoint_left.mpr fun i hi hc => (mem_sdiff.mp (hC hc)).2 (hB hi)
    have d1 : A \ (B ∪ C)=A \ B := by ext x; simp; grind
    have d2 : (B ∪ C) \ A=C := by ext x; simp; grind
    have d3 : Disjoint (A \ B) C := disjoint_left.mpr fun i hi hc =>
      (mem_sdiff.mp (hC hc)).2 (mem_sdiff.mp hi).1
    refine ⟨B∪C,by rw [card_union_of_disjoint dj,cb,cc]; omega,?_⟩
    rw [d1,d2,form,card_union_of_disjoint d3,card_sdiff_of_subset hB,cb,cc]

end MathlibExt.Probability
