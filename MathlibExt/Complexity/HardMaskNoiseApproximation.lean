/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The best hard coordinate mask keeps the largest soft retentions at each budget.**
On label $S$ the product-noise multiplier is $\prod_{i\in S}r_i$ and the mask $B$ has
multiplier $1_{S\subseteq B}$. Their squared Hilbert–Schmidt distance equals
$\prod_i(1+r_i^2)+2^{|B|}-2\prod_{i\in B}(1+r_i)$. For nonnegative retentions an exact
budget is optimized precisely by selecting the largest entries, allowing boundary ties.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.28, p. 88, asks for the Walsh expansion after averaging
unobserved coordinates, and Proposition 2.47, p. 55, gives scalar noise multipliers. This result
gives the squared Hilbert–Schmidt distance of heterogeneous product noise to a hard coordinate
projection, characterises all minimisers at each fixed size and proves their existence for every
$k\le n$; these are proved here. -/
theorem hard_mask_noise_approximation {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    let loss := fun B : Finset (Fin n) => ∑ S : Finset (Fin n),
      ((∏ i∈S,r i)-(if S⊆B then 1 else 0))^2
    let ranked := fun B : Finset (Fin n) => ∀ i∈B,∀ j,j∉B → r j≤r i
    (∀ B,loss B=(∏ i,(1+(r i)^2))+2^B.card-2*(∏ i∈B,(1+r i))) ∧
      (∀ B,(∀ C : Finset (Fin n),C.card=B.card → loss B≤loss C) ↔ ranked B) ∧
      ∀ k ≤ n,∃ B : Finset (Fin n),B.card=k ∧ ranked B := by
  classical
  intro loss ranked
  let w := fun i => 1+r i
  have wp i : 0<w i := by dsimp [w]; linarith only [hr i]
  have cost B : loss B=(∏ i,(1+(r i)^2))+2^B.card-2*(∏ i∈B,w i) := by
    have e S : ((∏ i∈S,r i)-(if S⊆B then 1 else 0))^2=(∏ i∈S,(r i)^2)+
        (if S⊆B then 1 else 0)-2*(if S⊆B then (∏ i∈S,r i) else 0) := by
      rw [prod_pow]; split_ifs <;> ring
    have sets : (univ.filter fun S : Finset (Fin n) => S⊆B)=B.powerset := by ext; simp
    dsimp only [loss]; simp_rw [e,sum_sub_distrib,sum_add_distrib,←mul_sum]
    rw [←sum_filter,←sum_filter,sets,←powerset_univ,←prod_one_add,←prod_one_add]; simp [w]
  have compare B C (card : (C : Finset (Fin n)).card=B.card) :
      loss B≤loss C ↔ (∏ i∈C,w i)≤∏ i∈B,w i := by
    rw [cost,cost,card]; constructor <;> intro h <;> linarith
  have iff B : (∀ C : Finset (Fin n),C.card=B.card → loss B≤loss C) ↔ ranked B := by
    constructor
    · intro opt i hi j hj; let T := B.erase i; have hT : j∉T := fun h => hj (mem_of_mem_erase h)
      have sz : (insert j T).card=B.card := by
        rw [card_insert_of_notMem hT,card_erase_of_mem hi]
        have := card_pos.mpr ⟨i,hi⟩; omega
      have le := (compare _ _ sz).mp (opt _ sz); rw [prod_insert hT,←mul_prod_erase B w hi] at le
      have pw : 0<∏ l∈T,w l := prod_pos fun l _ => wp l
      exact (by dsimp only [w] at le; change _≤_ ; linarith only [(le_of_mul_le_mul_right le pw)] )
    · intro rankedB C card; apply (compare _ _ card).mpr
      let T := B∩C
      have tB : T⊆B := inter_subset_left; have tC : T⊆C := inter_subset_right
      have sizes : (C \ T).card=(B \ T).card := by
        rw [card_sdiff_of_subset tC,card_sdiff_of_subset tB,card]
      let e := Fintype.equivOfCardEq (α := ↥(C \ T)) (β := ↥(B \ T))
        (by simpa only [Fintype.card_coe] using sizes)
      have le (j : ↥(C \ T)) : w j≤w (e j) := by
        have v := mem_sdiff.mp (e j).property; have z := mem_sdiff.mp j.property
        have miss : (j:Fin n)∉B := fun h => z.2 (mem_inter.mpr ⟨h,z.1⟩)
        dsimp only [w]; linarith only [rankedB _ v.1 _ miss]
      have prodLe : (∏ j : ↥(C \ T),w j) ≤ ∏ j : ↥(C \ T),w (e j) :=
        prod_le_prod₀ (fun j _ => (wp _).le) (fun j _ => le j)
      rw [e.prod_comp (fun i : ↥(B \ T) => w i)] at prodLe
      simp only [prod_coe_sort] at prodLe
      rw [←prod_sdiff tC,←prod_sdiff tB]
      exact mul_le_mul_of_nonneg_right prodLe (prod_nonneg fun j _ => (wp j).le)
  refine ⟨cost,iff,?_⟩; intro k hk; let L := (univ : Finset (Fin n)).powersetCard k
  obtain ⟨B,mem,best⟩ := exists_min_image L loss (powersetCard_nonempty.mpr (by simpa using hk))
  have sz := (mem_powersetCard.mp mem).2
  exact ⟨B,sz,(iff B).mp (fun C h =>
    best C (mem_powersetCard.mpr ⟨subset_univ _,h.trans sz⟩))⟩

end BooleanCube
