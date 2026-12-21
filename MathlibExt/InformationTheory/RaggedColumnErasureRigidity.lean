/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Root alignment at the designed weight of a ragged evaluation code

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§5.1, Construction 5.14, p. 139. Vadhan describes univariate Reed–Solomon evaluation. The unequal
column domains and the extremal alignment requirement are local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.RaggedColumnErasureRigidity

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Number of nonzero evaluations in one sampled column.**
In a finite set $S$ of ordinates over a field, count the positions at which the
vertical polynomial $p$ evaluates to a nonzero symbol. This is an integer count,
not a fraction of the column length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§5.1, Construction 5.14, p. 139. Vadhan evaluates a univariate message at field sites. The count
on an individual column is defined here. -/
def hits (S : Finset F) (p : F[X]) : ℕ := (S.filter (fun y ↦ p.eval y ≠ 0)).card

omit [DecidableEq F] in
private theorem rootcap (p : F[X]) (nz : p ≠ 0) (R : Finset F)
    (van : ∀ y ∈ R, p.eval y = 0) : R.card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots (p := p)
  intro y hy; exact (mem_roots nz).2 (van y (by simpa using hy))

private theorem splitcard (S : Finset F) (p : F[X]) :
    (S.filter (fun y ↦ p.eval y = 0)).card + hits S p = S.card := by
  exact card_filter_add_card_filter_not (fun y ↦ p.eval y = 0)

private theorem colbound (S : Finset F) (p : F[X]) (nz : p ≠ 0) {e : ℕ}
    (small : p.natDegree ≤ e) : S.card - e ≤ hits S p := by
  have cap := (rootcap p nz (S.filter (fun y ↦ p.eval y = 0))
    (fun _ h ↦ (mem_filter.mp h).2)).trans small
  have eq := splitcard S p; omega

private noncomputable def vanish (R : Finset F) : F[X] := ∏ j ∈ R, (X - C j)

omit [DecidableEq F] in
private theorem vdeg (R : Finset F) : (vanish R).natDegree = R.card := by
  unfold vanish; rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C j)]; simp

omit [DecidableEq F] in
private theorem vzero (R : Finset F) (i : F) : (vanish R).eval i = 0 ↔ i ∈ R := by
  simp [vanish,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

/-- **A ragged evaluation grid meets its designed support bound exactly at aligned roots.**
Let $H,J$ be disjoint sets of field abscissas, with tall columns in $H$ and at least two short
columns in $J$. Each tall column has more than $b$ ordinates; each short one has between $e+1$
and $b$. Vertical degrees are at most $e$.
At every ordinate the horizontal values on all columns fit a polynomial of degree at
most $|H|$. A nonzero sampled word can have weight at most the sum of the short-column
heights minus $e$ per short column if and only if the short columns share $e$ ordinates.
Thus equal column sizes within each group do not by themselves decide attainability.
The intended regime has $e>0$ and at least one tall column, but the theorem assumes neither.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§5.1, Construction 5.14, p. 139. Vadhan gives univariate Reed–Solomon evaluation. The criterion
for shared roots across unequal column inventories is proved here. -/
theorem alignment (H J : Finset F) (S : F → Finset F) (e b : ℕ)
    (two : 2 ≤ J.card) (sep : Disjoint H J)
    (tall : ∀ i ∈ H, b < (S i).card) (short : ∀ i ∈ J, e < (S i).card ∧ (S i).card ≤ b) :
    (∃ P : F → F[X], (∀ i ∈ H ∪ J, (P i).natDegree ≤ e) ∧
      (∀ y : F, ∃ q : F[X], q.natDegree ≤ H.card ∧ ∀ i ∈ H ∪ J, (P i).eval y = q.eval i) ∧
      (∃ i ∈ H ∪ J, ∃ y ∈ S i, (P i).eval y ≠ 0) ∧
      (∑ i ∈ H ∪ J, hits (S i) (P i)) ≤ ∑ i ∈ J, ((S i).card - e)) ↔
      ∃ R : Finset F, R.card = e ∧ ∀ i ∈ J, R ⊆ S i := by
  classical
  obtain ⟨j0,hj0⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have eb := (short j0 hj0).1.trans_le (short j0 hj0).2
  constructor
  · rintro ⟨P,deg,poly,⟨i0,hi0,y0,_,nz⟩,weight⟩
    let w := fun i ↦ hits (S i) (P i)
    let U := H.filter (fun i ↦ P i ≠ 0)
    let A := H.filter (fun i ↦ P i = 0)
    let Z := J.filter (fun i ↦ P i = 0)
    have au : A.card + U.card = H.card := card_filter_add_card_filter_not _
    have dz : Disjoint A Z := sep.mono (filter_subset _ _) (filter_subset _ _)
    obtain ⟨q,dq,obs⟩ := poly y0
    have qnz : q ≠ 0 := by intro h; apply nz; rw [obs i0 hi0,h,eval_zero]
    have limit := rootcap q qnz (A ∪ Z) (by
      intro i hi; rcases mem_union.mp hi with h | h
      · obtain ⟨m,z⟩ := mem_filter.mp h; rw [← obs i (mem_union_left _ m),z,eval_zero]
      · obtain ⟨m,z⟩ := mem_filter.mp h; rw [← obs i (mem_union_right _ m),z,eval_zero])
    rw [card_union_of_disjoint dz] at limit
    have zu : Z.card ≤ U.card := by omega
    have price : U.card*(b-e+1) ≤ ∑ i ∈ H, w i := calc
      _ = ∑ _i ∈ U, (b-e+1) := by simp
      _ ≤ ∑ i ∈ U,w i := by
        apply sum_le_sum; intro i hi; obtain ⟨m,ne⟩ := mem_filter.mp hi
        have bound := colbound (S i) _ ne (deg i (mem_union_left _ m)); have lt := tall i m
        dsimp [w]; omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    have loss : (∑ i ∈ J,((S i).card-e)) ≤ (∑ i ∈ J,w i) + Z.card*(b-e) := calc
      _ ≤ ∑ i ∈ J,(w i + if P i = 0 then b-e else 0) := by
        apply sum_le_sum; intro i m; by_cases h : P i = 0
        · rw [ite_eq_left h]; have v := (short i m).2; omega
        · rw [ite_eq_right h,add_zero]; exact colbound _ _ h (deg _ (mem_union_right _ m))
      _ = _ := by rw [sum_add_distrib,← Finset.sum_filter]; simp [Z]
    have tot : (∑ i ∈ H,w i) + (∑ i ∈ J,w i) ≤ ∑ i ∈ J,((S i).card-e) := by
      simpa only [sum_union sep] using weight
    have empty : U.card = 0 := by
      have h := Nat.mul_le_mul_right (b-e) zu; rw [Nat.mul_add,Nat.mul_one] at price; omega
    have killed (i) (hi : i ∈ H) : P i = 0 := by
      by_contra ne
      have m : i ∈ U := mem_filter.mpr ⟨hi, ne⟩
      rw [card_eq_zero.mp empty] at m
      simp at m
    have live (i) (hi : i ∈ J) : P i ≠ 0 := by
      intro z; have m : i ∈ Z := mem_filter.mpr ⟨hi,z⟩; have hz := Finset.card_pos.mpr ⟨i,m⟩; omega
    have lb (i) (hi : i ∈ J) := colbound (S i) (P i) (live i hi) (deg i (mem_union_right _ hi))
    have totJ : (∑ i ∈ J, ((S i).card-e)) = ∑ i ∈ J,w i :=
      le_antisymm (sum_le_sum lb) (by omega)
    have exactw := (sum_eq_sum_iff_of_le (s := J) lb).mp totJ
    let rootsAt := fun i ↦ (S i).filter (fun y ↦ (P i).eval y = 0)
    have rc (i) (m : i ∈ J) : (rootsAt i).card = e := by
      have a := exactw i m; change (S i).card - e = hits (S i) (P i) at a
      have h := splitcard (S i) (P i); have hgt := (short i m).1; dsimp [rootsAt]; omega
    refine ⟨rootsAt j0,rc _ hj0,?_⟩; intro i mi y my
    obtain ⟨q',dq',obs'⟩ := poly y
    have all : q' = 0 := by
      by_contra ne
      have cap := rootcap q' ne (insert j0 H) (by
        intro x m; rcases mem_insert.mp m with eqx | m
        · subst x; rw [← obs' j0 (mem_union_right _ hj0)]; exact (mem_filter.mp my).2
        · rw [← obs' x (mem_union_left _ m),killed x m,eval_zero])
      have out : j0 ∉ H := fun hm ↦ Finset.disjoint_left.mp sep hm hj0
      rw [card_insert_of_notMem out] at cap; omega
    by_contra notin
    have out : y ∉ rootsAt i := fun h ↦ notin (mem_filter.mp h).1
    have cap := rootcap (P i) (live i mi) (insert y (rootsAt i)) (by
      intro a m; rcases mem_insert.mp m with rfl | m
      · rw [obs' i (mem_union_right _ mi),all,eval_zero]
      · exact (mem_filter.mp m).2)
    rw [card_insert_of_notMem out,rc i mi] at cap; have h := deg i (mem_union_right H mi); omega
  · rintro ⟨R,card,common⟩
    let P := fun i ↦ C ((vanish H).eval i) * vanish R
    have ev (i y : F) : (P i).eval y = (vanish H).eval i * (vanish R).eval y := by simp [P]
    have ledeg (i) : (P i).natDegree ≤ e := (natDegree_C_mul_le _ _).trans (by rw [vdeg,card])
    have outside (i) (hi : i ∈ J) : i ∉ H := fun h ↦ Finset.disjoint_left.mp sep h hi
    have zz (i) (hi : i ∈ J) (y : F) : (P i).eval y = 0 ↔ y ∈ R := by
      rw [ev,mul_eq_zero,vzero,vzero]; simp [outside i hi]
    obtain ⟨y,mem,notmem⟩ := exists_mem_notMem_of_card_lt_card (show R.card < (S j0).card by
      rw [card]; exact (short j0 hj0).1)
    refine ⟨P, fun i _ ↦ ledeg i, ?_,
      ⟨j0, mem_union_right _ hj0, y, mem, fun h ↦ notmem ((zz _ hj0 _).1 h)⟩, ?_⟩
    · intro y
      refine ⟨C ((vanish R).eval y) * vanish H,
        (natDegree_C_mul_le _ _).trans (by rw [vdeg]), ?_⟩
      intro i _; rw [ev,eval_mul,eval_C,mul_comm]
    · rw [sum_union sep]; have zero : ∑ i ∈ H,hits (S i) (P i) = 0 := by
        apply sum_eq_zero; intro i hi; simp [hits,ev,(vzero H i).2 hi]
      rw [zero,zero_add]; apply sum_le_sum; intro i hi
      have eq : (S i).filter (fun y ↦ (P i).eval y = 0) = R := by
        ext y; simp only [mem_filter,zz i hi]; exact ⟨And.right,fun h ↦ ⟨common i hi h,h⟩⟩
      have ct := splitcard (S i) (P i); rw [eq,card] at ct; omega

end MathlibExt.InformationTheory.RaggedColumnErasureRigidity
