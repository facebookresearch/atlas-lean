/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Pair and triple omission decks recover quadratic energies up to two uniform shifts.**
A degree-two product-space score has a main-effect energy at each site and an energy
on each unordered pair. Omitting sites loses every component incident to a deleted
site. Suppose two tables of energies have omission readings differing by $A$ on all
pairs and by $B$ on all triples. On finitely many sites, at least four, each incident load then
shifts by $z=A-B/3$, each pair energy by $v=2z-A$, and each main energy by $z-(n-1)v$. Conversely
these shifts give exactly the two observed offsets. Neither deck needs an absolute zero. Pair
weights outside two-element sets are immaterial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.19, p. 212, identifies the frequencies retained by a
product-space coordinate projection. The two independent calibration gauges for degree-two
omission decks are proved here. -/
theorem two_deck_omission_gauges {I : Type*} [Fintype I] [DecidableEq I]
    (many : 4 ≤ Fintype.card I) (p q : I → ℝ) (g h : Finset I → ℝ) (A B : ℝ) :
    let L := fun (p : I → ℝ) (g : Finset I → ℝ) i => p i+∑ j∈univ.erase i,g {i,j}
    let P := fun f g i j => L f g i+L f g j-g {i,j}
    let T := fun f g i j k => L f g i+L f g j+L f g k-g {i,j}-g {i,k}-g {j,k}
    let z := A-B/3; let v := 2*z-A; let c := (Fintype.card I:ℝ)-1
    ((∀ i j,i≠j → P p g i j-P q h i j=A) ∧
      ∀ i j k,i≠j → i≠k → j≠k → T p g i j k-T q h i j k=B) ↔
      (∀ i,p i-q i=z-c*v) ∧ ∀ i j,i≠j → g {i,j}-h {i,j}=v := by
  classical
  intro L P T z v c
  let d := fun i => L p g i-L q h i
  have outside i j (ne : i≠j) : ∃ k l : I,k≠l ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
    let S := (univ.erase i).erase j
    have hj : j∈univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    have size : 1<S.card := by
      dsimp only [S]; rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ]; omega
    obtain ⟨k,hk,l,hl,kl⟩ := one_lt_card.mp size
    obtain ⟨kj,ki⟩ := mem_erase.mp hk; obtain ⟨lj,li⟩ := mem_erase.mp hl
    exact ⟨k,l,kl,(ne_of_mem_erase ki).symm,(ne_of_mem_erase li).symm,kj.symm,lj.symm⟩
  have load i (ev : ∀ i j,i≠j → g {i,j}-h {i,j}=v) : d i=p i-q i+c*v := by
    have sums : (∑ j∈univ.erase i,(g {i,j}-h {i,j}))=c*v := by
      rw [sum_congr rfl (fun j hj => ev i j (Ne.symm (ne_of_mem_erase hj)))]
      simp [c,card_erase_of_mem (mem_univ i),Nat.cast_sub (by omega : 1≤Fintype.card I)]
    rw [sum_sub_distrib] at sums; dsimp only [d,L]; linarith only [sums]
  constructor
  · rintro ⟨pair,tri⟩
    have three i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : d i+d j+d k=3*A-B := by
      have x := pair i j ij; have y := pair i k ik; have w := pair j k jk
      have t := tri i j k ij ik jk
      dsimp only [P,T,d] at x y w t ⊢; linarith only [x,y,w,t]
    have flat i j : d i=d j := by
      by_cases ne : i=j; · rw [ne]
      obtain ⟨k,l,kl,ik,il,jk,jl⟩ := outside i j ne
      linarith only [three i k l ik il kl,three j k l jk jl kl]
    have all i : d i=z := by
      have card : 1<(univ.erase i).card := by rw [card_erase_of_mem (mem_univ i),card_univ]; omega
      obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp card
      have t := three i j k (Ne.symm (ne_of_mem_erase hj)) (Ne.symm (ne_of_mem_erase hk)) jk
      dsimp only [z]; linarith only [t,flat i j,flat i k]
    have ev i j (ne : i≠j) : g {i,j}-h {i,j}=v := by
      have t := pair i j ne; have u := all i; have w := all j
      dsimp only [P,d,v] at t u w ⊢; linarith only [t,u,w]
    exact ⟨fun i => by linarith only [load i ev,all i],ev⟩
  · rintro ⟨main,edge⟩
    have eq i : L p g i-L q h i=z := by change d i=z; rw [load i edge,main]; ring
    constructor
    · intro i j ne; dsimp only [P,v]; linarith only [eq i,eq j,edge i j ne]
    · intro i j k ij ik jk; have a := edge i j ij; have b := edge i k ik; have c := edge j k jk
      have x := eq i; have y := eq j; have w := eq k; dsimp only [T,v,z] at a b c x y w ⊢
      linarith only [a,b,c,x,y,w]

end MathlibExt.Probability
