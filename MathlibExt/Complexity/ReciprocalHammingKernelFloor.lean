/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset MeasureTheory
open scoped BigOperators Interval

/-- **The reciprocal Hamming kernel distinguishes cube laws with sharp floor $1/(n+1)$.**
On $n$ bits put $K(x,y)=1/(1+d(x,y))$, where $d$ counts differing coordinates. The parity
on a set of $j$ bits is an eigenvector with eigenvalue the integral from zero to one of
$(1-t)^j(1+t)^{n-j}$. The full parity attains the least eigenvalue, $1/(n+1)$. The kernel
quadratic form of any real mass difference dominates its squared Euclidean norm divided by
$n+1$, so distinct mass tables always have positive discrepancy.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.8, p. 25, gives the parity coefficient formula. The
reciprocal-distance kernel eigenvalues and sharp lower bound are proved here. -/
theorem reciprocal_hamming_kernel_floor (n : ℕ) :
    let d := fun (x y : BoolCube n) => (univ.filter fun i => x i≠y i).card
    let K := fun (f : BoolCube n → ℝ) (x : BoolCube n) => ∑ y, (1:ℝ)/((d x y:ℝ)+1)*f y
    let e := fun (S : Finset (Fin n)) => ∫ t in (0:ℝ)..1,(1-t)^S.card*(1+t)^(n-S.card)
    (∀ S x,K (cubeChi n S) x=e S*cubeChi n S x) ∧ e univ=1/((n:ℝ)+1) ∧
      (∀ S,1/((n:ℝ)+1)≤e S) ∧ ∀ f,(∑ x,(f x)^2)/((n:ℝ)+1)≤∑ x,f x*K f x := by
  classical
  intro d K e
  let g := fun (S : Finset (Fin n)) (t : ℝ) => (1-t)^S.card*(1+t)^(n-S.card)
  have cont S : Continuous (g S) := by dsimp [g]; fun_prop
  have tensor (S : Finset (Fin n)) (t : ℝ) (x : BoolCube n) :
      (∑ y,t^(d x y)*cubeChi n S y)=g S t*cubeChi n S x := by
    let a := fun (i : Fin n) b => (if x i=b then (1:ℝ) else t)*(if i∈S then cubeVal b else 1)
    have factor y : t^(d x y)*cubeChi n S y=∏ i,a i (y i) := by
      dsimp only [a]; rw [prod_mul_distrib]; congr 1
      · rw [prod_ite]; simp [d]
      · simp [cubeChi,prod_ite_mem]
    simp_rw [factor]; rw [←Fintype.prod_sum]; simp only [Fintype.sum_bool]
    have one i : a i true+a i false=
        (if i∈S then 1-t else 1+t)*(if i∈S then cubeVal (x i) else 1) := by
      cases h : x i <;> by_cases m : i∈S <;> simp [a,h,m] <;> ring
    simp_rw [one]; rw [prod_mul_distrib,prod_ite]
    simp [g,cubeChi,prod_ite_mem,filter_notMem_eq_sdiff,card_sdiff_of_subset]
  have monomial (k : ℕ) : (∫ t in (0:ℝ)..1,t^k)=1/((k:ℝ)+1) := by simp [integral_pow]
  have eigen S x : K (cubeChi n S) x=e S*cubeChi n S x := by
    dsimp only [K,e]; simp_rw [←monomial,←intervalIntegral.integral_mul_const]
    have ig (y : BoolCube n) :
        IntervalIntegrable (fun t : ℝ => t^(d x y)*cubeChi n S y) volume 0 1 :=
      ((continuous_pow (d x y)).mul continuous_const).intervalIntegrable _ _
    rw [←intervalIntegral.integral_finsetSum (fun j (_ : j∈univ) => ig j)]
    apply intervalIntegral.integral_congr; intro t _; exact tensor S t x
  have full : e univ=1/((n:ℝ)+1) := by
    dsimp only [e]; simp only [card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,mul_one]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1]
    simp only [sub_self,sub_zero]; exact monomial n
  have bound S : 1/((n:ℝ)+1)≤e S := by
    rw [←full]; apply intervalIntegral.integral_mono_on zero_le_one
      ((cont _).intervalIntegrable _ _) ((cont _).intervalIntegrable _ _)
    intro t ht; dsimp only [g]; simp only [card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,mul_one]
    have h : S.card+(n-S.card)=n := by have := card_le_univ S; simp at this; omega
    conv_lhs => rw [←h,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht.2])
      (by linarith only [ht.1]) _)
      (pow_nonneg (by linarith only [ht.2]) _)
  refine ⟨eigen,full,bound,?_⟩; intro f
  let c := boolFourierCoeff n f
  have spec x : K f x=∑ S,(e S*c S)*cubeChi n S x := by
    dsimp only [K]; conv_lhs => enter [2,y,2]; rw [←sum_boolFourierCoeff_mul_cubeChi f y]
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro S _
    simp_rw [mul_left_comm ((1:ℝ)/_),←mul_sum]; change c S*K (cubeChi n S) x=_; rw [eigen]; ring
  have cf S : boolFourierCoeff n (K f) S=e S*c S := by
    rw [funext spec,boolFourierCoeff_sum_mul_cubeChi]
  have h : (𝔼 x,(f x)^2)/((n:ℝ)+1)≤𝔼 x,f x*K f x := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_mul_eq_sum_boolFourierCoeff_mul,sum_div]
    apply sum_le_sum; intro S _; rw [cf]; dsimp only [c]; let v := boolFourierCoeff n f S
    calc v^2/((n:ℝ)+1) = 1/((n:ℝ)+1)*v^2 := by ring
         _ ≤ e S*v^2 := mul_le_mul_of_nonneg_right (bound S) (sq_nonneg v)
         _ = _ := by dsimp only [v]; ring
  simp only [expect_eq_sum_div_two_pow] at h; have p : 0<(2:ℝ)^n := by positivity
  calc _ = ((∑ x,(f x)^2)/2^n/((n:ℝ)+1))*2^n := by field_simp
       _ ≤ _ := (mul_le_mul_of_nonneg_right h p.le).trans_eq (div_mul_cancel₀ _ p.ne')

end BooleanCube
