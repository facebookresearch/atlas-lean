/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory Real Finset
open scoped BigOperators

/-- **Fitting a single Gaussian translate in squared error selects a doubled-variance mode.**
Take a nonempty finite positive mixture of unnormalized Gaussian translates of one width,
$k_u(x)=\exp(-b(x-u)^2)$ with $b>0$. At any proposed center $z$ the best amplitude is
$h(z)=\sum_i w_i\exp(-b(z-u_i)^2/2)$. Excess integrated squared error at that center is
$\sqrt{\pi/(2b)}$ times the squared amplitude error. A translate with free amplitude is a
global least-squares fit precisely when its center maximizes $h$ and its amplitude is $h(z)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. For
finitely many equal-width Gaussian translates the integrated squared error of fitting one
translate with free amplitude, its optimal amplitude and the resulting doubled-variance mode
criterion are proved here. -/
theorem gaussian_mixture_single_kernel_fit {I : Type*} [Fintype I] [Nonempty I] (u w : I → ℝ)
    (weights : ∀ i, 0 < w i) (b : ℝ) (width : 0 < b) :
    let k := fun z x : ℝ => exp (-b*(x-z)^2)
    let f := fun x => ∑ i,w i*k (u i) x
    let h := fun z => ∑ i,w i*exp (-(b/2)*(z-u i)^2)
    let c := sqrt (π/(2*b))
    let L := fun z a => ∫ x,(f x-a*k z x)^2
    (∀ z a,L z a=(∫ x,f x^2)-c*h z^2+c*(a-h z)^2) ∧
      ∀ z a,(∀ y t,L z a≤L y t) ↔ a=h z ∧ ∀ y,h y≤h z := by
  classical
  intro k f h c L
  have cp : 0<c := sqrt_pos.mpr (div_pos pi_pos (by positivity))
  have hpos z : 0<h z := sum_pos (fun i _ => mul_pos (weights i) (exp_pos _)) univ_nonempty
  have point z y x : k z x*k y x=exp (-(b/2)*(z-y)^2)*exp (-(2*b)*(x-(z+y)/2)^2) := by
    dsimp only [k]; rw [←exp_add,←exp_add]; congr 1; ring
  have int z y : Integrable (fun x => k z x*k y x) := by
    simp_rw [point]
    exact ((integrable_exp_neg_mul_sq (by positivity : 0<2*b)).comp_sub_right ((z+y)/2)).const_mul _
  have inner z y : (∫ x,k z x*k y x)=c*exp (-(b/2)*(z-y)^2) := by
    simp_rw [point]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x => exp (-(2*b)*x^2)),
      integral_gaussian,mul_comm]
  have mix z : Integrable (fun x => f x*k z x) := by
    dsimp only [f]; simp_rw [sum_mul,mul_assoc]
    exact integrable_finsetSum _ (fun i _ => (int _ _).const_mul _)
  have sqI : Integrable (fun x => f x^2) := by
    simp_rw [sq]
    dsimp only [f]; simp_rw [sum_mul_sum]
    apply integrable_finsetSum; intro i _; apply integrable_finsetSum; intro j _
    simp_rw [mul_mul_mul_comm (w i) _ (w j)]; exact (int _ _).const_mul _
  have data z : (∫ x,f x*k z x)=c*h z := by
    dsimp only [f,h]; simp_rw [sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ => (int _ _).const_mul _),mul_sum]
    apply sum_congr rfl; intro i _; rw [integral_const_mul,inner,sub_sq_comm (u i) z]; ring
  have exactLoss z a : L z a=(∫ x,f x^2)-c*h z^2+c*(a-h z)^2 := by
    have rep x : (f x-a*k z x)^2=f x^2-(2*a)*(f x*k z x)+a^2*(k z x*k z x) := by ring
    have i : Integrable (fun x => f x^2-2*a*(f x*k z x)) := sqI.sub ((mix z).const_mul _)
    dsimp only [L]; simp_rw [rep]; rw [integral_add i ((int z z).const_mul (a^2)),
      integral_sub sqI (show Integrable (fun x => 2*a*(f x*k z x)) from (mix z).const_mul _),
      integral_const_mul,integral_const_mul,data,inner,sub_self]; simp; ring
  refine ⟨exactLoss,?_⟩; intro z a; constructor
  · intro best; have self := best z (h z)
    rw [exactLoss,exactLoss,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] at self
    have amp : a=h z := by
      by_contra ne; linarith only [self,mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    refine ⟨amp,?_⟩; intro y; have vs := best y (h y); rw [amp] at vs
    simp only [exactLoss,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] at vs
    have le : h y^2≤h z^2 := le_of_mul_le_mul_left (by linarith only [vs] : c*h y^2≤c*h z^2) cp
    exact (sq_le_sq₀ (hpos y).le (hpos z).le).mp le
  · rintro ⟨rfl,mode⟩ y t
    simp only [exactLoss,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos y).le (mode y) 2) cp.le,
      mul_nonneg cp.le (sq_nonneg (t-h y))]

end MathlibExt.Probability
