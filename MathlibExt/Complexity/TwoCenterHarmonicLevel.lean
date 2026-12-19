/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Purity at two distinct centers characterizes harmonic level tables.**
Assign real coefficients to the $k$-subsets of a finite coordinate set, with $k>0$.
When the centered variables are translated by a common $t$, the coefficient at $T$ of
size at most $k$ is $t^{k-|T|}$ times the sum of the coefficients over its $k$-supersets.
There are no terms of degree below $k$ at a single nonzero translation if and only if
all the immediate downward sums at size $k-1$ vanish. In that case the entire homogeneous
polynomial is invariant under *every* common translation. The identities hold for real
inputs and in particular for centered bit inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, centers and rescales the individual bits in a
product law. The two-center test for harmonicity is proved here. -/
theorem two_center_harmonic_level {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ)
    (pk : 0 < k) (a : Finset I → ℝ) (t : ℝ) (pt : t ≠ 0) :
    let F := (univ : Finset I).powersetCard k
    let D := fun T : Finset I => ∑ S∈F with T⊆S,a S
    let c := fun h (T : Finset I) => h^(k-T.card)*D T
    let H := fun x : I → ℝ => ∑ S∈F,a S*∏ i∈S,x i
    (∀ (h : ℝ) (x : I → ℝ),H (fun i => x i+h)=∑ T : Finset I,c h T*(∏ i∈T,x i)) ∧
      ((∀ T : Finset I,T.card<k → c t T=0) ↔ ∀ T : Finset I,T.card=k-1 → D T=0) ∧
      ((∀ T : Finset I,T.card=k-1 → D T=0) → ∀ (h : ℝ) (x : I → ℝ),H (fun i => x i+h)=H x) := by
  classical
  intro F D c H
  have member S (hs : S∈F) : S.card=k := (mem_powersetCard.mp hs).2
  have extn h (x : I → ℝ) : H (fun i => x i+h)=∑ T : Finset I,c h T*(∏ i∈T,x i) := by
    dsimp only [H]; have expand S (hs : S∈F) : a S*(∏ i∈S,(x i+h))=
        ∑ T : Finset I,if T⊆S then a S*(h^(k-T.card)*(∏ i∈T,x i)) else 0 := by
      rw [prod_add]
      rw [←sum_filter,show univ.filter (fun T : Finset I => T⊆S)=S.powerset by ext; simp]; rw
        [mul_sum]
      apply sum_congr rfl; intro T ht; have sub := mem_powerset.mp ht
      simp only [prod_const,card_sdiff_of_subset sub,member S hs]; ring
    rw [sum_congr rfl expand,sum_comm]; apply sum_congr rfl; intro T _; dsimp only [c,D]
    rw [sum_filter,Finset.mul_sum,Finset.sum_mul]; apply sum_congr rfl; intro S _
    split_ifs <;> ring
  have down T (small : T.card<k) : (∑ i∈univ\T,D (insert i T))=((k-T.card:ℕ):ℝ)*D T := by
    dsimp only [D]; simp_rw [sum_filter]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro S hs
    by_cases sub : T⊆S
    · have eq : (univ\T).filter (fun i => insert i T⊆S)=S\T := by
        ext i; simp [insert_subset_iff,sub,and_comm]
      rw [ite_eq_left sub,←sum_filter,eq,sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,
        member S hs]
    · have z i : ¬insert i T⊆S := fun h => sub ((subset_insert i T).trans h)
      simp [z,sub]
  have propagate (zero : ∀ T : Finset I,T.card=k-1 → D T=0) T (lt : T.card<k) : D T=0 := by
    induction d : k-T.card using Nat.strong_induction_on generalizing T with
    | ind d ih =>
      by_cases edge : T.card=k-1; · exact zero T edge
      have v := down T lt; have z : (∑ i∈univ\T,D (insert i T))=0 := by
        apply sum_eq_zero; intro i hi; have n := card_insert_of_notMem (mem_sdiff.mp hi).2
        apply ih (k-(insert i T).card) (by omega) _ (by omega) rfl
      rw [z] at v; exact (mul_eq_zero.mp v.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨extn,⟨?_,?_⟩,?_⟩
  · intro h T eq; exact (mul_eq_zero.mp (h T (by omega))).resolve_left (pow_ne_zero _ pt)
  · intro h T lt; dsimp only [c]; rw [propagate h T lt,mul_zero]
  · intro z h x; rw [extn]; dsimp only [H]
    have th : univ.filter (fun S : Finset I => S.card=k)=F := by ext; simp [F,mem_powersetCard]
    rw [←th,sum_filter]; apply sum_congr rfl; intro T _; by_cases eq : T.card=k
    · have e : F.filter (fun S => T⊆S)={T} := by
        ext S; simp only [mem_filter,mem_singleton]; constructor
        · rintro ⟨hs,ts⟩; exact (eq_of_subset_of_card_le ts (by rw [member _ hs,eq])).symm
        · rintro rfl; exact ⟨mem_powersetCard.mpr ⟨subset_univ _,eq⟩,Subset.rfl⟩
      simp [eq,c,D,e]
    · rw [ite_eq_right eq]; dsimp only [c]; rcases lt_or_gt_of_ne eq with lt|gt
      · rw [propagate z T lt,mul_zero,zero_mul]
      · have none : F.filter (fun S => T⊆S)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro S m; obtain ⟨hs,sub⟩ := mem_filter.mp m
          exact gt.not_ge ((card_le_card sub).trans_eq (member _ hs))
        simp [D,none]

end BooleanCube
