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

private def cov {I : Type*} [Fintype I] (p x y : I → ℝ) :=
  (∑ i,p i*(x i*y i))-(∑ i,p i*x i)*(∑ i,p i*y i)

private lemma upperBound {I : Type*} [Fintype I] (p x y : I → ℝ) (np : ∀ i, 0 ≤ p i)
    (one : (∑ i, p i) = 1) (M : ℝ) (nn : 0 ≤ M) (pair : ∀ i j, (x j - x i) * (y j - y i) ≤ M) :
    4*cov p x y≤M := by
  classical
  let a := ∑ i,p i*x i; let lo := univ.filter fun i => x i<a; let hi := univ.filter fun i => a<x i
  let u := fun i => p i*(a-x i); let v := fun i => p i*(x i-a)
  have split (f : I → ℝ) : (∑ i,p i*((x i-a)*f i))=(∑ j∈hi,v j*f j)-(∑ i∈lo,u i*f i) := by
    dsimp only [hi,lo,u,v]; rw [sum_filter,sum_filter,←sum_sub_distrib]; apply sum_congr rfl
    intro i _; rcases lt_trichotomy (x i) a with l|e|g <;> simp [*,le_of_lt,not_lt_of_ge] <;> ring
  have balance := split (fun _ => 1)
  simp only [mul_one,mul_sub,sum_sub_distrib,←sum_mul,one,one_mul] at balance
  let D := ∑ i∈lo,u i
  have total : (∑ j∈hi,v j)=D := by change a-a=_ at balance; linarith only [balance]
  have c : cov p x y=(∑ j∈hi,v j*y j)-(∑ i∈lo,u i*y i) := by
    rw [←split]; dsimp only [cov]
    simp_rw [sub_mul,mul_sub,sum_sub_distrib,mul_left_comm _ a,←mul_sum]; rfl
  have un i (mem : i∈lo) : 0≤u i := mul_nonneg (np i) (sub_nonneg.mpr (mem_filter.mp mem).2.le)
  have vn j (mem : j∈hi) : 0≤v j := mul_nonneg (np j) (sub_nonneg.mpr (mem_filter.mp mem).2.le)
  have dn : 0≤D := sum_nonneg un
  by_cases z : D=0
  · have low := (sum_eq_zero_iff_of_nonneg un).mp z
    have high := (sum_eq_zero_iff_of_nonneg vn).mp (total.trans z)
    rw [c,sum_eq_zero (fun j hj => by rw [high j hj,zero_mul]),
      sum_eq_zero (fun i hi => by rw [low i hi,zero_mul])]; simpa using nn
  have pos := lt_of_le_of_ne dn (Ne.symm z)
  have localBound i (il : i∈lo) j (jh : j∈hi) :
      4*u i*v j*(y j-y i)≤M*(p i*v j+u i*p j) := by
    have A := sub_pos.mpr (mem_filter.mp il).2; have B := sub_pos.mpr (mem_filter.mp jh).2
    have len := add_pos A B
    have bound : 4*(a-x i)*(x j-a)*(y j-y i)≤M*((a-x i)+(x j-a)) := by
      by_cases sign : 0≤y j-y i
      · apply le_of_mul_le_mul_right (a := (a-x i)+(x j-a)) _ len
        nlinarith only [mul_le_mul_of_nonneg_right (pair i j)
          (mul_nonneg (show (0:ℝ)≤4 by norm_num) (mul_nonneg A.le B.le)),
          mul_nonneg nn (sq_nonneg ((a-x i)-(x j-a)))]
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge sign)).trans
          (mul_nonneg nn len.le)
    have h := mul_le_mul_of_nonneg_left bound (mul_nonneg (np i) (np j))
    dsimp only [u,v]; linarith only [h]
  have all := sum_le_sum (s := lo) (fun i il => sum_le_sum (s := hi)
    (fun j jh => localBound i il j jh))
  have lhs : (∑ i∈lo,∑ j∈hi,4*u i*v j*(y j-y i))=4*D*cov p x y := by
    have term i j : 4*u i*v j*(y j-y i)=4*u i*(v j*y j)-4*(u i*y i)*v j := by ring
    simp_rw [term,sum_sub_distrib,←mul_sum,total,←sum_mul]
    rw [c]; dsimp only [D]; simp_rw [←mul_sum]; ring
  have rhs : (∑ i∈lo,∑ j∈hi,M*(p i*v j+u i*p j))=M*D*((∑ i∈lo,p i)+(∑ j∈hi,p j)) := by
    simp_rw [←mul_sum,sum_add_distrib,←mul_sum,total,←sum_mul]; dsimp only [D]; ring
  have dis : Disjoint lo hi := disjoint_left.mpr fun _ l h =>
    (mem_filter.mp l).2.asymm (mem_filter.mp h).2
  have cap : (∑ i∈lo,p i)+(∑ j∈hi,p j)≤1 := by
    rw [←sum_union dis,←one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => np i)
  rw [lhs,rhs] at all; apply le_of_mul_le_mul_right (a := D) _ pos
  nlinarith only [all,mul_le_mul_of_nonneg_left cap (mul_nonneg nn dn)]

/-- **Two latent states attain either extreme of mixture-induced binary covariance.**
Conditional on the latent state $i$, two events are independent with probabilities $x_i,y_i$.
Allow any mixing law on the finite nonempty state space. The full interval of covariances
has endpoints one quarter of the smallest and largest values of
$(x_i-x_j)(y_i-y_j)$, with repeated states permitted. Both endpoints are attained by
putting half the weight on each of the two states of a witnessing pair. In particular
mixing never induces negative covariance precisely when the two probability lists are
ordered in the same weak sense on every pair.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product probability laws. The
extremal covariance under arbitrary mixing of given binary product laws is proved here. -/
theorem binary_mixture_covariance_range {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (x y : I → Set.Icc (0 : ℝ) 1) :
    let X := fun i => (x i:ℝ); let Y := fun i => (y i:ℝ)
    let C := fun (p : I → ℝ) => (∑ i,p i*(X i*Y i))-(∑ i,p i*X i)*(∑ i,p i*Y i)
    let law := fun p : I → ℝ => (∀ i,0≤p i) ∧ (∑ i,p i)=1
    let d := fun ij : I × I => (X ij.1-X ij.2)*(Y ij.1-Y ij.2)
    let mid := fun (i j : I) (k : I) => (if i=k then (1:ℝ)/2 else 0)+(if j=k then 1/2 else 0)
    ∃ a b : I × I,IsLeast (Set.range d) (d a) ∧ IsGreatest (Set.range d) (d b) ∧
      {z | ∃ p,law p ∧ C p=z}=Set.Icc (d a/4) (d b/4) ∧ C (mid a.1 a.2)=d a/4 ∧
      C (mid b.1 b.2)=d b/4 ∧ ((∀ p,law p → 0≤C p) ↔ ∀ i j,0≤d (i,j)) := by
  classical
  intro X Y C law d mid
  obtain ⟨a,_,low⟩ := exists_min_image univ d univ_nonempty
  obtain ⟨b,_,high⟩ := exists_max_image univ d univ_nonempty
  let j := Classical.arbitrary I; have diag : d (j,j)=0 := by simp [d]
  have zlo := low (j,j) (mem_univ _); have zhi := high (j,j) (mem_univ _); rw [diag] at zlo zhi
  have feasible i j : law (mid i j) := ⟨fun k => by dsimp only [mid]; split_ifs <;> norm_num,
    by norm_num [mid,sum_add_distrib]⟩
  have id i j : C (mid i j)=d (i,j)/4 := by
    have e (f : I → ℝ) : (∑ k,mid i j k*f k)=(f i+f j)/2 := by
      simp [mid,add_mul,ite_mul,sum_add_distrib]; ring
    dsimp only [C,d]; rw [e,e,e]; ring
  have limits p (h : law p) : d a/4≤C p ∧ C p≤d b/4 := by
    have u := upperBound p X Y h.1 h.2 (d b) zhi (fun i j => high (j,i) (mem_univ _))
    have l := upperBound p X (fun i => -Y i) h.1 h.2 (-d a) (neg_nonneg.mpr zlo)
      (fun i j => by
        have e := low (j,i) (mem_univ _); dsimp only [d] at e
        linarith only [e])
    have neg : cov p X (fun i => -Y i)= -C p := by simp [cov,C,mul_neg,sum_neg_distrib]; ring
    exact ⟨by linarith only [l,neg],by change 4*C p≤d b at u; linarith only [u]⟩
  refine ⟨a,b,⟨Set.mem_range_self _,fun _ ⟨i,e⟩ => e ▸ low i (mem_univ _)⟩,
    ⟨Set.mem_range_self _,fun _ ⟨i,e⟩ => e ▸ high i (mem_univ _)⟩,?_,id ..,id ..,?_⟩
  · ext z; constructor
    · rintro ⟨p,h,rfl⟩; exact limits p h
    · intro h; let g := fun (t : ℝ) i => (1-t)*mid a.1 a.2 i+t*mid b.1 b.2 i
      have zero : g 0=mid a.1 a.2 := by funext i; simp [g]
      have last : g 1=mid b.1 b.2 := by funext i; simp [g]
      obtain ⟨t,mem,hit⟩ := intermediate_value_Icc (zero_le_one' ℝ)
        (show Continuous (fun t => C (g t)) by dsimp only [C,g]; fun_prop).continuousOn
        (show z∈Set.Icc (C (g 0)) (C (g 1)) by rwa [zero,last,id,id])
      refine ⟨g t,⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr mem.2) ((feasible ..).1 i))
        (mul_nonneg mem.1 ((feasible ..).1 i)),?_⟩,hit⟩
      dsimp only [g]; simp_rw [sum_add_distrib,←mul_sum,(feasible ..).2]; ring
  · constructor
    · intro h i j; linarith only [h _ (feasible i j),id i j]
    · intro h p hp; exact (div_nonneg (h a.1 a.2) (by norm_num)).trans (limits p hp).1

end MathlibExt.Probability
