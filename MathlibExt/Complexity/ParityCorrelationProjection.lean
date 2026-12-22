/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Least-squares repair of a cube correlation profile by random parity laws.**
A random parity chooses a frequency set with nonnegative probabilities totaling one.
Its correlation at each shift is the resulting average parity character there. For
any real target table, the nearest such profile in uniform mean square is unique.
Its probabilities are the positive parts of the target's Walsh coefficients minus a
single threshold, selected to make their sum one. For any other law, the excess loss
is its squared coefficient displacement plus twice its mass-weighted shortfall below
the threshold at discarded frequencies.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.18, p. 37, asks for orthogonality of distinct Fourier levels
and the squared norm within one level. Least-squares repair by a probability mixture of parity
kernels is proved here. -/
theorem parity_correlation_projection {n : ℕ} (f : BoolCube n → ℝ) :
    let c := boolFourierCoeff n f
    let K := fun (p : Finset (Fin n) → ℝ) (x : BoolCube n) => ∑ S,p S*cubeChi n S x
    let ok := fun (p : Finset (Fin n) → ℝ) => (∀ S,0≤p S) ∧ (∑ S,p S)=1
    let cost := fun p => 𝔼 x,(K p x-f x)^2
    ∃ t : ℝ,let q := fun S => max (c S-t) 0
      ok q ∧ (∀ u : ℝ,(∑ S,max (c S-u) 0)=1 ↔ u=t) ∧ ∀ p,ok p →
        cost p-cost q=(∑ S,(p S-q S)^2)+2*(∑ S,p S*max (t-c S) 0) ∧
        cost q≤cost p ∧ (cost p=cost q ↔ p=q) := by
  classical
  intro c K ok cost
  let H := fun t : ℝ => ∑ S,max (c S-t) 0
  obtain ⟨s,_,big⟩ := exists_max_image univ c univ_nonempty
  let b := c s
  have cont : Continuous H := by dsimp only [H]; fun_prop
  have right : H b=0 := sum_eq_zero (fun S _ => max_eq_right (sub_nonpos.mpr (big S (mem_univ _))))
  have left : 1≤H (b-1) := by
    have eq : max (c s-(b-1)) 0=1 := by dsimp [b]; simp
    apply eq.ge.trans; exact single_le_sum (fun S _ => le_max_right (c S-(b-1)) 0) (mem_univ s)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show b-1≤b by linarith) cont.continuousOn
    ⟨right.trans_le zero_le_one,left⟩
  let q := fun S => max (c S-t) 0
  have unique a b' (lt : a<b') (e : H b'=1) : H b'<H a := by
    apply sum_lt_sum (fun S _ => max_le_max_right 0 (sub_le_sub_left lt.le _))
    obtain ⟨S,_,pos⟩ := (sum_pos_iff_of_nonneg (fun S _ => le_max_right (c S-b') 0)).mp
      (show 0<H b' by rw [e]; norm_num)
    have v : 0<c S-b' := by by_contra! no; rw [max_eq_right no] at pos; exact lt_irrefl _ pos
    exact ⟨S,mem_univ _,by rw [max_eq_left v.le,max_eq_left (by linarith : 0≤c S-a)]; linarith⟩
  have parse p : cost p=∑ S,(p S-c S)^2 := by
    rw [show cost p=𝔼 x,((fun x => K p x-f x) x)^2 from rfl,expect_sq_eq_sum_boolFourierCoeff_sq]
    simp only [boolFourierCoeff_sub,K,boolFourierCoeff_sum_mul_cubeChi,c]
  refine ⟨t,⟨fun _ => le_max_right ..,ht⟩,?_,?_⟩
  · intro u; change H u=1 ↔ _; constructor
    · intro eu; rcases lt_trichotomy u t with lt|eq|lt
      · have h := unique _ _ lt ht; rw [ht,eu] at h; exact (lt_irrefl _ h).elim
      · exact eq
      · have h := unique _ _ lt eu; rw [ht,eu] at h; exact (lt_irrefl _ h).elim
    · rintro rfl; exact ht
  · intro p hp; change ok p at hp
    have each S : (p S-c S)^2-(q S-c S)^2=(p S-q S)^2+2*p S*max (t-c S) 0-2*t*(p S-q S) := by
      dsimp only [q]; rcases le_total t (c S) with le|le
      · rw [max_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonpos.mpr le)]; ring
      · rw [max_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]; ring
    have sums : (∑ S,(p S-q S))=0 := by rw [sum_sub_distrib,hp.2,show (∑ S,q S)=1 from ht,sub_self]
    have eq : cost p-cost q=(∑ S,(p S-q S)^2)+2*(∑ S,p S*max (t-c S) 0) := by
      rw [parse,parse,←sum_sub_distrib]; simp_rw [each,mul_assoc]
      rw [sum_sub_distrib,sum_add_distrib,
        ←mul_sum,←mul_sum,←mul_sum,sums,mul_zero,mul_zero,sub_zero]
    have ss := sum_nonneg (s := univ) (fun S _ => sq_nonneg (p S-q S))
    have zz := sum_nonneg (s := univ) (fun S _ => mul_nonneg (hp.1 S) (le_max_right (t-c S) 0))
    refine ⟨eq,by linarith only [eq,ss,zz],⟨?_,fun e => by rw [e]⟩⟩
    intro e; have zero : (∑ S,(p S-q S)^2)=0 := by linarith only [e,eq,ss,zz]
    funext S; exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
      ((sum_eq_zero_iff_of_nonneg (fun S _ => sq_nonneg (p S-q S))).mp zero S (mem_univ _)))

end BooleanCube
