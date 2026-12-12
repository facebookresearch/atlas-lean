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

private theorem gramExchange {I J : Type*} (A : Finset I) (B : Finset J) (m : I → J → ℝ) :
    (∑ i∈A,∑ j∈A,(∑ s∈B,m i s*m j s)^2)=∑ s∈B,∑ t∈B,(∑ i∈A,m i s*m i t)^2 := by
  let g := fun i j s t => (m i s*m j s)*(m i t*m j t)
  have step i : (∑ j∈A,∑ s∈B,∑ t∈B,g i j s t)=∑ s∈B,∑ t∈B,∑ j∈A,g i j s t := by
    rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]
  simp_rw [sq,sum_mul_sum]
  change (∑ i∈A,∑ j∈A,∑ s∈B,∑ t∈B,g i j s t)=_
  simp_rw [step]; rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]
  apply sum_congr rfl; intro t _; apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; dsimp [g]; ring

/-- **Spatial truncation of a Walsh band leaks exactly its kernel mass across the cut.**
For any set $A$ of points of the finite cube and any band $B$ of Walsh labels, truncate each
band character to $A$. Their combined squared coefficients outside $B$ sum to the squared
band-kernel entries from $A$ to its complement divided by the squared cube size. Thus zero
leakage means the unnormalized band kernel vanishes on every pair across that cut.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.8 and Parseval’s theorem, p. 25, give the coefficient and
norm formulas. The two-sided leakage identity for a space mask and a frequency mask, and its
exact vanishing criterion in terms of the band kernel across the cut, are proved here. -/
theorem walsh_mask_leakage {n : ℕ} (A : Finset (BoolCube n)) (B : Finset (Finset (Fin n))) :
    let f := fun S (x : BoolCube n) => if x∈A then cubeChi n S x else 0
    let K := fun x y : BoolCube n => ∑ S∈B,cubeChi n S x*cubeChi n S y
    let L := ∑ S∈B,∑ T∈Bᶜ,(boolFourierCoeff n (f S) T)^2
    L*(2:ℝ)^(2*n)=(∑ x∈A,∑ y∈Aᶜ,K x y^2) ∧
      (L=0 ↔ ∀ x∈A,∀ y∉A,K x y=0) := by
  classical
  intro f K L
  let N := (2:ℝ)^n
  have inside : (∑ x∈A,∑ y∈A,K x y^2)=∑ S∈B,∑ T∈B,((boolFourierCoeff n (f S) T)*N)^2 := by
    have block S T : boolFourierCoeff n (f S) T*N=∑ x∈A,cubeChi n S x*cubeChi n T x := by
      rw [boolFourierCoeff_eq_sum_div_two_pow,div_mul_cancel₀ _ (by positivity)]
      simp only [f,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [block]; exact gramExchange A B (fun x S => cubeChi n S x)
  have totalS S : (∑ T,(boolFourierCoeff n (f S) T*N)^2)=(A.card:ℝ)*N := by
    simp_rw [mul_pow]; rw [←sum_mul,←expect_sq_eq_sum_boolFourierCoeff_sq,expect_eq_sum_div_two_pow]
    have eq x : f S x^2=if x∈A then (1:ℝ) else 0 := by
      by_cases hx : x∈A <;> simp [f,hx,sq,cubeChi_mul_self]
    simp_rw [eq]; rw [←sum_filter]; simp [N]; field_simp
  have totalX x : (∑ y,K x y^2)=(B.card:ℝ)*N := by
    let a := fun S => if S∈B then cubeChi n S x else 0
    have eq y : K x y=∑ S,a S*cubeChi n S y := by simp [K,a,ite_mul]
    have p := expect_sq_eq_sum_boolFourierCoeff_sq (K x)
    have coeff S : boolFourierCoeff n (K x) S=a S := by
      rw [funext eq,boolFourierCoeff_sum_mul_cubeChi]
    rw [expect_eq_sum_div_two_pow] at p; simp_rw [coeff] at p
    have sqr S : a S^2=if S∈B then (1:ℝ) else 0 := by
      by_cases hs : S∈B <;> simp [a,hs,sq,cubeChi_mul_self]
    simp_rw [sqr] at p; rw [←sum_filter] at p
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at p
    exact (div_eq_iff (by positivity)).mp p
  have comp {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (g : I → ℝ) :
      (∑ j∈sᶜ,g j)=(∑ j,g j)-∑ j∈s,g j := by linarith only [sum_add_sum_compl s g]
  have powN : (2:ℝ)^(2*n)=N^2 := by dsimp [N]; rw [mul_comm,pow_mul]
  have id : L*(2:ℝ)^(2*n)=∑ x∈A,∑ y∈Aᶜ,K x y^2 := by
    have left S : (∑ T∈Bᶜ,(boolFourierCoeff n (f S) T*N)^2)=
        A.card*N-∑ T∈B,(boolFourierCoeff n (f S) T*N)^2 := by
      rw [comp B (fun T => (boolFourierCoeff n (f S) T*N)^2),totalS]
    have right x : (∑ y∈Aᶜ,K x y^2)=B.card*N-∑ y∈A,K x y^2 := by
      rw [comp A (fun y => K x y^2),totalX]
    dsimp only [L]; rw [powN]; simp_rw [sum_mul,←mul_pow,left,right,sum_sub_distrib,inside]
    simp only [sum_const,nsmul_eq_mul]; ring
  refine ⟨id,?_⟩
  have z : (∑ x∈A,∑ y∈Aᶜ,K x y^2)=0 ↔ ∀ x∈A,∀ y∉A,K x y=0 := by
    rw [sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => sq_nonneg (K x y))]
    simp_rw [sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (K _ y)),mem_compl]; simp
  rw [←z,←id]; simp

end BooleanCube
