/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Probability.BooleanCubeMoments
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Bounded cube scores can have substantial variance with every influence small.**
For every positive input length $n$, clip the sum of the $n$ independent fair signs,
divided by $\sqrt{6n}$, to the interval $[-1,1]$. Its mean is zero and its variance is at
least $1/12$, while changing any one input has quadratic influence at most $1/(6n)$.
Thus the logarithmic influence lower bound for Boolean-valued outputs cannot extend to
all bounded real outputs of variance bounded below.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.20, p. 273, which asks for failure of the KKL conclusion for
bounded real-valued tests of variance bounded below and suggests truncating a normalized sign
sum. The scale, explicit variance lower bound and individual influence estimates are proved
here. -/
theorem clipped_sum_influences (n : ℕ) (hn : 0 < n) :
    let S := fun x : BoolCube n => ∑ i, cubeVal (x i)
    let f := fun x => max (-1:ℝ) (min 1 (S x/sqrt (6*n)))
    (∀ x, f x ∈ Set.Icc (-1:ℝ) 1) ∧ (𝔼 x,f x)=0 ∧ 1/12 ≤ boolVariance f ∧
      ∀ i, boolInfluence f i ≤ 1/(6*n) := by
  intro S f; let d := sqrt (6*(n:ℝ)); have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have dp : 0<d := sqrt_pos.mpr (by positivity); have ds : d^2=6*n := sq_sqrt (by positivity)
  let c := fun t : ℝ => max (-1) (min 1 t)
  have neg t : c (-t)= -c t := by
    dsimp only [c]; rcases le_total t (-1) with h|h <;> rcases le_total t 1 with u|u <;> grind
  let e : BoolCube n ≃ BoolCube n :=
    {toFun := fun x i => !x i,invFun := fun x i => !x i,left_inv := by intro; funext i; simp,
     right_inv := by intro; funext i; simp}
  have flip x : S (e x)= -S x := by simp [S,e,sum_neg_distrib]
  have odd x : f (e x)= -f x := by change c (S (e x)/d)= -c (S x/d); rw [flip,neg_div,neg]
  have em := Fintype.expect_equiv e (fun x => -f x) f (fun x => (odd x).symm)
  rw [expect_neg_distrib] at em; have zero : (𝔼 x,f x)=0 := by linarith
  refine ⟨fun x => ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩,zero,?_,?_⟩
  · have two : (𝔼 x,S x^2)=(n:ℝ) := by
      rw [expect_eq_sum_div_two_pow,div_eq_iff (by positivity)]
      have T := MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.sum_rademacher_sq_real n
        (fun _ => (1:ℝ))
      dsimp only [S]
      simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at T
      have e (b : Bool) : cubeVal b=if b then 1 else -1 := by cases b <;> rfl
      rw [mul_comm (n:ℝ)]; simpa only [e] using T
    have four : (𝔼 x,S x^4)≤3*(n:ℝ)^2 := by
      rw [expect_eq_sum_div_two_pow,div_le_iff₀ (by positivity)]
      exact (MetaMathlibExt.sum_cubeVal_fourth_le n).trans_eq (mul_comm ..)
    have lo t : t^2-t^4≤(c t)^2 := by
      by_cases h : t≤ -1
      · have e : c t= -1 := max_eq_left ((min_le_right ..).trans h)
        rw [e]; nlinarith only [sq_nonneg (t^2-1),sq_nonneg t,sq_nonneg (t^2-1/2)]
      by_cases u : t≤1
      · rw [show c t=t by dsimp [c]; rw [min_eq_right u,max_eq_right (le_of_not_ge h)]]
        nlinarith [sq_nonneg (t^2)]
      · rw [show c t=1 by dsimp [c]; rw [min_eq_left (le_of_not_ge u)]; norm_num]
        nlinarith [sq_nonneg (t^2-1/2)]
    have lb := expect_le_expect (s := univ) fun x _ => lo (S x/d)
    simp only [div_pow,expect_sub_distrib, ← expect_div,two] at lb
    have rat := div_le_div_of_nonneg_right four (pow_nonneg dp.le 4)
    have R : (n:ℝ)/d^2-(3*(n:ℝ)^2)/d^4=1/12 := by rw [show d^4=(d^2)^2 by ring,ds]; field_simp; ring
    rw [boolVariance_eq_expect_sq_sub_sq,zero]; norm_num; change _≤𝔼 x,(c (S x/d))^2
    linarith only [lb,rat,R]
  · intro i
    have lip t u : |c t-c u|≤|t-u| := by
      simp only [c,max_comm (-1:ℝ),min_comm (1:ℝ)]
      exact (abs_max_sub_max_le_abs ..).trans (by simpa using abs_min_sub_min_le_max t 1 u 1)
    have dif x : |S x-S (flipCoord x i)|=2 := by
      change |(∑ j,cubeVal (x j))-∑ j,cubeVal (flipCoord x i j)|=2
      rw [← sum_sub_distrib,sum_eq_single i]; · cases h : x i <;> norm_num [h]
      · intro j _ ne; simp [flipCoord_apply_of_ne _ ne]
      · simp
    have pt x : ((f x-f (flipCoord x i))/2)^2≤1/(6*n) := by
      have h := lip (S x/d) (S (flipCoord x i)/d); rw [← sub_div,abs_div,dif,abs_of_pos dp] at h
      have sq := sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2/d) |>.mpr h
      rw [sq_abs,div_pow,ds] at sq; change ((c (S x/d)-c (S (flipCoord x i)/d))/2)^2≤_
      rw [div_pow,div_le_iff₀ (by norm_num : 0<(2:ℝ)^2)]; convert sq using 1; ring
    exact (expect_le_expect (s := univ) fun x _ => pt x).trans_eq (Fintype.expect_const _)

end BooleanCube
