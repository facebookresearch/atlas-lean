/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The sharp squared one-to-two convolution bound is the energy of the cube kernel.**
For every signed input, output energy is at most the kernel energy times the squared mean
absolute input size. A point density attains this bound.
For every mean-one input the energy difference
is half its pair-weighted squared translation difference. For densities this averages over
two independent shifts drawn from the input law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.26, p. 30, identifies convolution of independent cube
densities, and Proposition 1.25 on that page expresses convolution through translation. The
sharp signed one-to-two bound, its attainment by a point density and the exact two-translate
energy difference for mean-one signed inputs (a deficit for densities) are proved here. -/
theorem cube_convolution_endpoint_energy {n : ℕ} (h : BoolCube n → ℝ) :
    let E := fun f : BoolCube n → ℝ => 𝔼 x,f x^2
    let N := fun f : BoolCube n → ℝ => 𝔼 x,|f x|
    (∀ C : ℝ,(∀ f,E (boolConv f h) ≤ C*N f^2) ↔ E h ≤ C) ∧
      ∀ p : BoolCube n → ℝ,(𝔼 y,p y)=1 →
        E h-E (boolConv p h)=(𝔼 x,𝔼 y,𝔼 z,p y*p z*(h (cubeMul x y)-h (cubeMul x z))^2)/2 := by
  classical
  intro E N
  have bound f S : |boolFourierCoeff n f S| ≤ N f := by
    rw [boolFourierCoeff_eq_expect]; apply (abs_expect_le univ _).trans_eq
    apply expect_congr rfl; intro x _; rw [abs_mul]
    rcases cubeChi_eq_one_or_neg_one S x with v|v <;> simp [v]
  have main f : E (boolConv f h) ≤ E h*N f^2 := by
    dsimp only [E]
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_sq_eq_sum_boolFourierCoeff_sq,sum_mul]
    apply sum_le_sum; intro S _; rw [boolFourierCoeff_boolConv,mul_pow,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (bound f S))).mpr (bound f S)
  constructor
  · intro C; constructor
    · intro all; let e : BoolCube n := fun _ => true; let f := fun y => if y=e then (2:ℝ)^n else 0
      have one : N f=1 := by simp [N,f,expect_eq_sum_div_two_pow,abs_ite]
      have same : boolConv f h=h := by
        funext x; dsimp only [boolConv,f]; rw [expect_eq_sum_div_two_pow]
        simp_rw [ite_mul,zero_mul]
        have eq : cubeMul x e=x := by funext i; dsimp [cubeMul,e]; cases x i <;> rfl
        simp [eq]
      simpa [one,same] using all f
    · intro le f; exact (main f).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))
  · intro p mp; let v := fun x y => h (cubeMul x y)
    let m := fun x => 𝔼 y,p y*v x y
    have e x y z : p y*p z*(v x y-v x z)^2 =
        (p y*v x y^2)*p z-2*(p y*v x y)*(p z*v x z)+p y*(p z*v x z^2) := by ring
    have row x : (𝔼 y,𝔼 z,p y*p z*(v x y-v x z)^2)=2*((𝔼 y,p y*v x y^2)-m x^2) := by
      simp_rw [e,expect_add_distrib,expect_sub_distrib,←mul_expect,mp,mul_one]
      simp_rw [←expect_mul,mp,one_mul,←mul_expect]; dsimp [m]; ring
    have total : (𝔼 x,𝔼 y,p y*v x y^2)=E h := by
      rw [expect_comm]; simp_rw [←mul_expect]
      change (𝔼 y,p y*(𝔼 x,(fun z => h z^2) (cubeMul x y)))=_
      have t y : (𝔼 x,(fun z => h z^2) (cubeMul x y))=E h := expect_comp_cubeMul (fun z => h z^2) y
      simp_rw [t]; rw [←expect_mul,mp,one_mul]
    change E h-(𝔼 x,m x^2)=(𝔼 x,𝔼 y,𝔼 z,p y*p z*(v x y-v x z)^2)/2
    simp_rw [row,←mul_expect,expect_sub_distrib,total]; ring

end BooleanCube
