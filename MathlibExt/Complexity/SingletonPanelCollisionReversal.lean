/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private theorem tripleCollision {I : Type*} [Fintype I] (p q : I → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ i, 0 ≤ q i) (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1)
    (matchOne : ∀ i, p i * (1 - p i) ^ 2 = q i * (1 - q i) ^ 2) :
    ∑ i, p i ^ 2 = ∑ i, q i ^ 2 := by
  classical
  let A := univ.filter fun i => p i≠q i
  have mem i : i∈A ↔ p i≠q i := by simp [A]
  have rel i (hi : i∈A) : (1-p i-q i)^2=p i*q i := by
    have h : (p i-q i)*((1-p i-q i)^2-p i*q i)=0 := by linear_combination matchOne i
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ((mem i).mp hi)))
  have total : ∑ i∈A,(p i+q i)≤2 := calc
    _ ≤ ∑ i,(p i+q i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      add_nonneg (pn i) (qn i)
    _ = 2 := by rw [sum_add_distrib,pm,qm]; norm_num
  have large i (hi : i∈A) : (2:ℝ)<3*(p i+q i) := by
    have ub := (single_le_sum (fun j (_ : j∈A) => add_nonneg (pn j) (qn j)) hi).trans total
    by_contra! small
    nlinarith only [rel i hi,sq_pos_of_ne_zero (sub_ne_zero.mpr ((mem i).mp hi)),
      mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr ub)]
  have few : A.card≤2 := by
    by_contra! many
    have e := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0<A.card)) large
    rw [sum_const,←mul_sum] at e; simp only [nsmul_eq_mul] at e
    have three : (3:ℝ)≤A.card := by exact_mod_cast many
    linarith
  have mass : ∑ i∈A,(p i-q i)=0 := by
    rw [sum_subset (subset_univ A) (fun i _ ni => sub_eq_zero.mpr (by
      by_contra ne; exact ni ((mem i).mpr ne))),sum_sub_distrib,pm,qm,sub_self]
  apply sub_eq_zero.mp; rw [←sum_sub_distrib,←sum_subset (subset_univ A) (fun i _ ni => by
    have e : p i=q i := by by_contra ne; exact ni ((mem i).mpr ne)
    rw [e,sub_self])]
  rcases eq_or_lt_of_le few with two|one
  · obtain ⟨i,j,ij,e⟩ := card_eq_two.mp two
    have hi : i∈A := by simp [e]
    have hj : j∈A := by simp [e]
    rw [e,sum_pair ij] at mass total ⊢
    have bal : p i-q i=q j-p j := by linarith
    have sq := congrArg (fun x : ℝ => x^2) bal
    have fact : (p i+q i-(p j+q j))*(3*(p i+q i+(p j+q j))-8)=0 := by
      nlinarith only [rel i hi,rel j hj,sq]
    have neg : 3*(p i+q i+(p j+q j))-8<0 := by linarith
    have sums := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right neg.ne)
    have x : p i=q j := by linarith
    have y : p j=q i := by linarith
    rw [x,y]; ring
  · by_cases empty : A=∅
    · simp [empty]
    · have h : A.card=1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega
      obtain ⟨i,e⟩ := card_eq_one.mp h
      simp only [e,sum_singleton] at mass ⊢; rw [sub_eq_zero.mp mass,sub_self]

/-- **Named singleton rates can lose pair agreement when the sampling panel grows.**
On a finite set draw names independently from a nonnegative law of total mass one. For
each name record its unconditioned probability of occurring exactly once in the panel;
the readings below omit their common factor, the panel size. Equal labelled readings for
three draws force two candidate laws to have the same probability of agreement on two
fresh draws. For four draws this need not hold: two strictly positive laws on four named
outcomes give identical singleton readings, yet even their pair agreement differs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent finite draws. The
singleton comparison and the loss of identification are proved here. -/
theorem singleton_panel_collision_reversal :
    (∀ {I : Type} [Fintype I] (p q : I → ℝ), (∀ i,0≤p i) → (∀ i,0≤q i) →
      (∑ i,p i)=1 → (∑ i,q i)=1 → (∀ i,p i*(1-p i)^2=q i*(1-q i)^2) →
      (∑ i,p i^2)=∑ i,q i^2) ∧
      ∃ p q : Fin 4 → ℝ, (∀ i,0<p i ∧ 0<q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧
        (∀ i,p i*(1-p i)^3=q i*(1-q i)^3) ∧ (∑ i,p i^2)<∑ i,q i^2 := by
  refine ⟨fun p q a b c d e => tripleCollision p q a b c d e,?_⟩
  let den := fun z : ℝ => (z+1)*(z^2+1)
  let H := fun z : ℝ => z^3/den z; let L := fun z : ℝ => 1/den z
  let G := fun z : ℝ => H z-L z
  have pos z (hz : 0<z) : 0<den z := by dsimp [den]; positivity
  have same z (hz : 0<z) : H z*(1-H z)^3=L z*(1-L z)^3 := by
    dsimp only [H,L]; field_simp [(pos z hz).ne']; dsimp only [den]; ring
  let x : ℝ := 1331/4641; let y : ℝ := 1000/4641
  have cont : ContinuousOn G (Icc (6/5:ℝ) (13/10)) := by
    dsimp [G,H,L,den]; fun_prop (disch := intro z hz; exact (pos z (by linarith [hz.1])).ne')
  obtain ⟨z,hz,gap⟩ := intermediate_value_Icc (by norm_num : (6/5:ℝ)≤13/10) cont
    (show 2*(x-y)∈Icc (G (6/5)) (G (13/10)) by norm_num [G,H,L,den,x,y])
  have zp : 0<z := by linarith [hz.1]
  change H z-L z=2*(x-y) at gap
  have bound : L z≤1/4 := by
    dsimp [L]; rw [div_le_div_iff₀ (pos z zp) (by norm_num : (0:ℝ)<4)]
    dsimp [den]; have a : 1≤z^2 := by nlinarith [hz.1,sq_nonneg (z-1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (show 0≤z+1 by linarith),a,hz.1]
  have smooth : H z+L z=1-z/(z^2+1) := by
    dsimp only [H,L]; field_simp [(pos z zp).ne',show z^2+1≠0 by positivity]; dsimp [den]; ring
  have sep : x+y<H z+L z := by
    rw [smooth]; apply lt_sub_iff_add_lt.mpr
    apply (lt_sub_iff_add_lt').mp ?_
    rw [div_lt_iff₀ (by positivity : 0<z^2+1)]; dsimp [x,y]
    nlinarith only [mul_pos (show 0<z-11/10 by linarith [hz.1])
      (show 0<(11/10:ℝ)*z-1 by linarith [hz.1])]
  let c := 1-2*x-L z
  have cp : 0<c := by dsimp [c,x]; linarith only [bound]
  have lp : 0<L z := one_div_pos.mpr (pos z zp)
  have hp : 0<H z := div_pos (pow_pos zp _) (pos z zp)
  refine ⟨![x,x,L z,c],![y,y,H z,c],?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [x,y,cp,lp,hp]
  · simp [Fin.sum_univ_four,c]; ring
  · simp [Fin.sum_univ_four,c]; linarith only [gap]
  · intro i; fin_cases i <;> norm_num [x,y,(same z zp).symm]
  · simp [Fin.sum_univ_four]; have d : 0<x-y := by norm_num [x,y]
    nlinarith only [mul_pos d (sub_pos.mpr sep),
      show (H z-L z)*(H z+L z)=2*(x-y)*(H z+L z) by rw [gap]]

end MathlibExt.Probability
