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

/-- **The least cube-noise transition determines its largest common uniform component.**
For $|\rho|\le1$ every row of the $n$-bit noise kernel dominates $c$ times the uniform
law, where $c=(1-|\rho|)^n$. No larger constant works, even for any one fixed starting
point. The noisy value of a nonnegative table is at least $c$ times its average, so it is
strictly positive for a nonzero table when $|\rho|<1$. The oscillation of a noisy table
with values in $[l,u]$ is at most $(1-c)(u-l)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.31, p. 63, which asks for positivity preservation and strict
improvement inside the correlation interval. The largest uniform component, its extremizing
input and output, and the resulting oscillation bound are proved here for the finite uniform
cube. -/
theorem cube_noise_uniform_component (n : ℕ) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    let K := fun x y : BoolCube n => ∏ i,(1+ρ*cubeVal (x i)*cubeVal (y i))/2
    let c := (1-|ρ|)^n
    (∀ x, IsGreatest {a : ℝ | ∀ y, a/2^n≤K x y} c) ∧
      (∀ (f : BoolCube n → ℝ), (∀ y, 0≤f y) → ∀ x,c*(𝔼 y,f y)≤boolNoiseOp ρ f x) ∧
      (|ρ|<1 → ∀ (f : BoolCube n → ℝ), (∀ y,0≤f y) → (∃ z,0<f z) → ∀ x,0<boolNoiseOp ρ f x) ∧
      ∀ (f : BoolCube n → ℝ) l u, (∀ y,f y∈Set.Icc l u) → ∀ x z,
        |boolNoiseOp ρ f x-boolNoiseOp ρ f z|≤(1-c)*(u-l) := by
  classical
  intro K c
  have cp : 0≤1-|ρ| := by linarith
  have lb x y : c/2^n≤K x y := by
    dsimp only [c,K]; rw [← div_pow]
    have eq : ((1-|ρ|)/2)^n=∏ _ : Fin n,((1-|ρ|)/2) := by
      simp only [prod_const,card_univ,Fintype.card_fin]
    rw [eq]
    apply prod_le_prod₀ (fun _ _ => by positivity); intro i _
    cases h : x i <;> cases g : y i <;> simp [cubeVal] <;> linarith [le_abs_self ρ,neg_le_abs ρ]
  have att x : ∃ y,K x y=c/2^n := by
    by_cases neg : ρ≤0
    · refine ⟨x,?_⟩; dsimp only [K,c]
      simp_rw [mul_assoc,cubeVal_mul_self,mul_one,prod_const,card_univ,Fintype.card_fin,div_pow]
      rw [abs_of_nonpos neg]; ring_nf
    · refine ⟨fun i => !(x i),?_⟩; dsimp only [K,c]
      have e i : ρ*cubeVal (x i)*cubeVal (!(x i))= -ρ := by
        cases h : x i <;> simp [cubeVal]
      simp_rw [e,prod_const,card_univ,Fintype.card_fin,div_pow]
      rw [abs_of_nonneg (by linarith)]; ring_nf
  have remain x : (∑ y,(K x y-c/2^n))=1-c := by
    have row : (∑ y,K x y)=1 := by
      simpa [boolNoiseOp,K] using congrFun (boolNoiseOp_const (n := n) ρ 1) x
    rw [sum_sub_distrib,row,sum_const,card_univ,card_boolCube,nsmul_eq_mul]; push_cast; field_simp
  have split f x : boolNoiseOp ρ f x=c*(𝔼 y,f y)+∑ y,(K x y-c/2^n)*f y := by
    rw [expect_eq_sum_div_two_pow]; dsimp only [boolNoiseOp]
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum]
    dsimp [K]; ring
  constructor
  · intro x; refine ⟨lb x,?_⟩; intro a h; obtain ⟨y,eq⟩ := att x
    have v := h y; rw [eq] at v; exact (div_le_div_iff_of_pos_right (by positivity)).mp v
  have floor (f : BoolCube n → ℝ) (pos : ∀ y,0≤f y) x : c*(𝔼 y,f y)≤boolNoiseOp ρ f x := by
    rw [split]; apply le_add_of_nonneg_right; apply sum_nonneg
    intro y _; exact mul_nonneg (sub_nonneg.mpr (lb x y)) (pos y)
  refine ⟨floor,?_,?_⟩
  · intro strict f pos ⟨z,hz⟩ x; apply lt_of_lt_of_le _ (floor f pos x)
    apply mul_pos (pow_pos (sub_pos.mpr strict) _); rw [expect_eq_sum_div_two_pow]
    exact div_pos (sum_pos' (fun y _ => pos y) ⟨z,mem_univ z,hz⟩) (by positivity)
  · intro f l u h x z; have bounds w :
        (1-c)*l≤∑ y,(K w y-c/2^n)*f y ∧ (∑ y,(K w y-c/2^n)*f y)≤(1-c)*u := by
      rw [← remain w]; simp only [sum_mul]; constructor <;> apply sum_le_sum <;> intro y _
      · exact mul_le_mul_of_nonneg_left (h y).1 (sub_nonneg.mpr (lb w y))
      · exact mul_le_mul_of_nonneg_left (h y).2 (sub_nonneg.mpr (lb w y))
    rw [split,split,abs_le]
    constructor <;> linarith only [(bounds x).1,(bounds x).2,(bounds z).1,(bounds z).2]

end BooleanCube
