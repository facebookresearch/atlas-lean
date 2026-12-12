/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Fair coordinates and disjoint biased masks are the two tests for independent parities.**
Take independent signs with means $m_i$ strictly between $-1$ and $1$. A row reports the
product of the signs in its mask. Their joint parity moments factor into the one-row means
(the independence criterion for signs) exactly under two conditions. For every nonempty
selection of rows touching fair coordinates, some fair coordinate occurs an odd number of
times; equivalently those rows restricted to fair coordinates are linearly independent over
$\mathbb F_2$. Any two distinct rows touching only biased coordinates must be disjoint.
There is no restriction on biased coordinates shared with a row that touches a fair one.
Empty masks, empty families, and means of either sign are included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies product bits with heterogeneous
interior biases. The independence criterion for a family of overlapping parity readouts is
proved here. -/
theorem independent_parity_readouts {I J : Type*} [Fintype I] [DecidableEq I]
    (m : I → ℝ) (hm : ∀ i, |m i| < 1) (A : J → Finset I) :
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    let P := fun (x : I → Bool) => ∏ i,(1+m i*sign (x i))/2
    let Y := fun j (x : I → Bool) => ∏ i∈A j,sign (x i)
    let c := fun (B : Finset J) i => (B.filter fun j => i∈A j).card
    let f := fun j => ∃ i∈A j,m i=0
    (∀ B : Finset J,(∑ x,P x*(∏ j∈B,Y j x))=∏ j∈B,(∑ x,P x*Y j x)) ↔
      (∀ B : Finset J,B.Nonempty → (∀ j∈B,f j) → ∃ i,m i=0 ∧ Odd (c B i)) ∧
      ∀ j k,j≠k → ¬f j → ¬f k → Disjoint (A j) (A k) := by
  classical
  intro sign P Y c f
  let a := fun j => ∏ i∈A j,m i
  let D := fun B => ∏ i,if Odd (c B i) then m i else 1
  have one j x : Y j x=∏ i,if i∈A j then sign (x i) else 1 := by simp [Y,prod_ite_mem]
  have expand (B : Finset J) x : (∏ j∈B,Y j x)=∏ i,(sign (x i))^(c B i) := by
    simp_rw [one]; rw [prod_comm]; apply prod_congr rfl; intro i _; simp [←prod_filter,c]
  have moment B : (∑ x,P x*(∏ j∈B,Y j x))=D B := by
    simp_rw [expand]; dsimp only [P,D]; simp_rw [←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i b => (1+m i*sign b)/2*(sign b)^c B i)]
    apply prod_congr rfl; intro i _; rcases Nat.even_or_odd (c B i) with h|h
    · simp [sign,h.neg_one_pow,Nat.not_odd_iff_even.mpr h]; ring
    · simp [sign,h.neg_one_pow,h]; ring
  have row j : (∑ x,P x*Y j x)=a j := by
    have z := moment {j}; simp only [prod_singleton] at z; rw [z]; dsimp only [D,c,a]
    rw [←Fintype.prod_ite_mem (A j) m]; apply prod_congr rfl; intro i _
    by_cases e : i∈A j <;> simp [filter_singleton,e]
  have zeros j : a j=0 ↔ f j := by simp [a,f,prod_eq_zero_iff]
  simp_rw [moment,row]
  constructor
  · intro all; constructor
    · intro B ne fair; obtain ⟨j,hj⟩ := ne; have z := all B
      rw [prod_eq_zero hj ((zeros j).mpr (fair j hj))] at z
      obtain ⟨i,_,h⟩ := prod_eq_zero_iff.mp z; by_cases o : Odd (c B i)
      · exact ⟨i,by simpa [o] using h,o⟩
      · simp [o] at h
    · intro j k ne fj fk; rw [disjoint_left]; intro i ij ik
      let B : Finset J := {j,k}
      let mixed := fun i => (if i∈A j then m i else 1)*(if i∈A k then m i else 1)
      have rhs : (∏ j∈B,a j)=∏ i,mixed i := by
        dsimp only [B,mixed]; rw [prod_insert (by simpa using ne),prod_singleton,prod_mul_distrib]
        simp [a,prod_ite_mem]
      have count i : c B i=(if i∈A j then 1 else 0)+(if i∈A k then 1 else 0) := by
        dsimp only [c,B]; rw [filter_insert]
        by_cases u : i∈A j <;> by_cases v : i∈A k <;> simp [u,v,filter_singleton,ne]
      let factor := fun i => if i∈A j ∧ i∈A k then m i^2 else 1
      have cell i : mixed i=(if Odd (c B i) then m i else 1)*factor i := by
        dsimp only [mixed,factor]; rw [count]
        by_cases u : i∈A j <;> by_cases v : i∈A k <;> norm_num [u,v,pow_two]
      have non : D B≠0 := by
        apply prod_ne_zero_iff.mpr; intro t _; split_ifs with o
        · rw [count] at o; by_contra z
          have h₁ : t∉A j := fun x => fj ⟨t,x,z⟩
          have h₂ : t∉A k := fun x => fk ⟨t,x,z⟩; simp [h₁,h₂] at o
        · exact one_ne_zero
      have eq := all B; rw [rhs] at eq; simp_rw [cell,prod_mul_distrib] at eq
      have prod : (∏ t,factor t)=1 := by
        apply mul_left_cancel₀ non; simpa only [mul_one] using eq.symm
      have le t : factor t≤1 := by
        dsimp only [factor]; split
        · exact ((sq_lt_one_iff_abs_lt_one _).mpr (hm t)).le
        · exact le_rfl
      have nn t : 0≤factor t := by dsimp only [factor]; split <;> positivity
      have st : (∏ t,factor t)<∏ _ : I,(1:ℝ) := prod_lt_prod₀ (fun t _ => by
        dsimp only [factor]; split_ifs with inBoth
        · exact sq_pos_of_ne_zero (fun z => fj ⟨t,inBoth.1,z⟩)
        · exact zero_lt_one) (fun t _ => le t) ⟨i,mem_univ _,by
          dsimp only [factor]; rw [ite_eq_left ⟨ij,ik⟩]
          exact (sq_lt_one_iff_abs_lt_one _).mpr (hm i)⟩
      simp [prod] at st
  · rintro ⟨ind,dis⟩ B
    by_cases existsFair : ∃ j∈B,f j
    · obtain ⟨j,hj,fj⟩ := existsFair; let C := B.filter f
      obtain ⟨i,zero,o⟩ := ind C ⟨j,mem_filter.mpr ⟨hj,fj⟩⟩ (fun _ h => (mem_filter.mp h).2)
      have eq : c C i=c B i  := by
        dsimp only [c,C]; congr 1; ext l; simp only [mem_filter]; constructor
        · tauto
        · rintro ⟨h,mem⟩; exact ⟨⟨h,⟨i,mem,zero⟩⟩,mem⟩
      rw [prod_eq_zero hj ((zeros j).mpr fj)]; apply prod_eq_zero (mem_univ i)
      rw [ite_eq_left (eq ▸ o),zero]
    · have bound i : c B i≤1 := by
        apply card_le_one.mpr; intro j u k v; obtain ⟨jb,ij⟩ := mem_filter.mp u
        obtain ⟨kb,ik⟩ := mem_filter.mp v
        by_contra ne; exact disjoint_left.mp (dis j k ne (fun h => existsFair ⟨j,jb,h⟩)
          (fun h => existsFair ⟨k,kb,h⟩)) ij ik
      have reindex j : a j=∏ i,if i∈A j then m i else 1 := by simp [a,prod_ite_mem]
      simp_rw [reindex]; rw [prod_comm]; apply prod_congr rfl; intro i _
      rw [←prod_filter]; simp only [prod_const]; change (if Odd (c B i) then m i else 1)=m i^c B i
      rcases (show c B i=0 ∨ c B i=1 by have := bound i; omega) with h|h <;> simp [h]

end MathlibExt.Probability
