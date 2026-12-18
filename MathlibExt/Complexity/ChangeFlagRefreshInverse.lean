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

/-- **Unlabeled changes identify the persistence and the three masses of a refresh chain.**
A stationary ternary chain redraws from a positive nonuniform law with probability $s>0$,
otherwise keeping its label. Let $m$ be the change probability, $j$ the probability of
changes on consecutive steps, and $h$ the probability of changes separated by one
intervening step. Both correlations use only change flags, not label names. These three
readings determine $s$ and the monic cubic whose roots are the three label masses with
multiplicity. Nonuniformity ensures that the covariance used as divisor is positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12, p. 236, asks about the coordinate refresh law for a
uniform alphabet. The recovery of a heterogeneous ternary law from an unlabeled stationary
change process is proved here. -/
theorem change_flag_refresh_inverse (p : Fin 3 → ℝ) (pp : ∀ i, 0 < p i)
    (mass : ∑ i, p i = 1) (a b : Fin 3) (hetero : p a ≠ p b) (s : ℝ) (ps : 0 < s) :
    let K := fun i j : Fin 3 => (if i=j then 1-s else 0)+s*p j
    let u := fun i => ∑ j∈univ.erase i,K i j
    let mean := ∑ i,p i*u i
    let j := ∑ i,∑ l∈univ.erase i,p l*K l i*u i
    let h := ∑ i,∑ l∈univ.erase i,p l*K l i*(∑ k,K i k*u k)
    let r := 1-(h-mean^2)/(j-mean^2)
    let S := 1-mean/r; let T := j/r^2-1+2*S
    0<j-mean^2 ∧ r=s ∧ ∀ t : ℝ,(∏ i,(t-p i))=t^3-t^2+(1-S)/2*t-(1-3*S+2*T)/6 := by
  classical
  intro K u m j h r S T
  have rest i : ∑ l∈univ.erase i,p l=1-p i := by
    have e := sum_erase_add univ p (mem_univ i); linarith only [mass,e]
  have change' i : u i=s*(1-p i) := by
    dsimp only [u]; rw [←rest,mul_sum]; apply sum_congr rfl; intro k hk
    dsimp only [K]; rw [ite_eq_right (Ne.symm (ne_of_mem_erase hk)),zero_add]
  have incoming i : (∑ l∈univ.erase i,p l*K l i)=p i*u i := by
    rw [change',←rest,←mul_assoc,mul_sum]; apply sum_congr rfl; intro l hl
    dsimp only [K]; rw [ite_eq_right (ne_of_mem_erase hl)]; ring
  have next i : (∑ k,K i k*u k)=(1-s)*u i+s*m := by
    dsimp only [K,m]; simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum,ite_mul,zero_mul]
    simp
  have jj : j=∑ i,p i*(u i)^2 := by
    dsimp only [j]; apply sum_congr rfl; intro i _; rw [←sum_mul,incoming]; ring
  have hh : h=(1-s)*j+s*m^2 := by
    dsimp only [h]; simp_rw [←sum_mul,incoming,next,mul_add]; rw [sum_add_distrib,jj]
    have v i : p i*u i*((1-s)*u i)=(1-s)*(p i*(u i)^2) := by ring
    simp_rw [v,←mul_sum,←sum_mul]; change _+m*(s*m)=_; ring
  have var : j-m^2=∑ i,p i*(u i-m)^2 := by
    rw [jj]; have v i : p i*(u i-m)^2=p i*(u i)^2-2*m*(p i*u i)+p i*m^2 := by ring
    simp_rw [v,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,mass,one_mul]
    change _=_-2*m*m+m^2; ring
  have positive : 0<j-m^2 := by
    rw [var]; apply sum_pos' (fun i _ => mul_nonneg (pp i).le (sq_nonneg _))
    have neq : u a≠u b := by
      intro e; rw [change',change'] at e; have v := mul_left_cancel₀ ps.ne' e
      exact hetero (by linarith only [v])
    by_cases v : u a=m
    · exact ⟨b,mem_univ _,mul_pos (pp b) (sq_pos_of_ne_zero (sub_ne_zero.mpr (v ▸ neq.symm)))⟩
    · exact ⟨a,mem_univ _,mul_pos (pp a) (sq_pos_of_ne_zero (sub_ne_zero.mpr v))⟩
  have rr : r=s := by
    dsimp only [r]; apply sub_eq_iff_eq_add.mpr; field_simp [positive.ne']; linear_combination -hh
  let P2 := ∑ i,(p i)^2; let P3 := ∑ i,(p i)^3
  have mm : m=s*(1-P2) := by
    dsimp only [m,P2]; rw [←mass]; simp_rw [change']; rw [mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  have jjj : j=s^2*(1-2*P2+P3) := by
    rw [jj]; simp_rw [change']; dsimp only [P2,P3]; conv_rhs => rw [←mass]
    rw [mul_add,mul_sub,mul_sum,mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have se : S=P2 := by dsimp only [S]; rw [rr,mm]; field_simp [ps.ne']; ring
  have te : T=P3 := by dsimp only [T]; rw [rr,jjj,se]; field_simp [ps.ne']; ring
  refine ⟨positive,rr,fun t => ?_⟩; rw [se,te]; dsimp only [P2,P3]
  have total : p 0+(p 1+p 2)=1 := by simpa [Fin.sum_univ_succ] using mass
  have eq : p 2=1-p 0-p 1 := by linarith only [total]
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ,eq]; ring

end MathlibExt.Probability
