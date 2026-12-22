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

/-- **Walsh row correlations determine the variance of trace probes sharing column signs.**
Consider a real symmetric matrix of finite order, given by its diagonal and upper triangle.
Assign one cube point to each column. Use a nonempty set of Walsh rows. Draw an independent
fair sign for each column and reuse that column's sign in every selected row. The mean of
the averaged quadratic probe is the trace.
Its variance sums $4A_{ij}^2 K_{ij}^2$ over $i<j$, where $K_{ij}$ is the average product of
row entries in those columns. It is exact precisely when each such product of factors vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.12(a–b), p. 36, concerns Walsh–Hadamard matrices, and
Proposition 1.8, p. 25, gives the coefficient formula. The exact joint-probe variance for a
chosen set of Walsh rows multiplied by independent random column signs, and the support
criterion for exact trace recovery, are proved here. -/
theorem signed_walsh_trace_probe_variance {m n : ℕ} (x : Fin m → BoolCube n)
    (R : Finset (Finset (Fin n))) (ne : R.Nonempty) (d : Fin m → ℝ) (a : Fin m × Fin m → ℝ) :
    let E := univ.filter (fun e : Fin m × Fin m => e.1<e.2)
    let t := ∑ i,d i
    let v := fun (z : BoolCube m) S i => cubeVal (z i)*cubeChi n S (x i)
    let H := fun z => (∑ S∈R,((∑ i,d i*v z S i^2)+
      2*∑ e∈E,a e*v z S e.1*v z S e.2))/(R.card:ℝ)
    let K := fun e : Fin m × Fin m => (∑ S∈R,cubeChi n S (x e.1)*cubeChi n S (x e.2))/(R.card:ℝ)
    (𝔼 z,H z)=t ∧ (𝔼 z,(H z-t)^2)=∑ e∈E,4*(a e)^2*(K e)^2 ∧
      ((∀ z,H z=t) ↔ ∀ e∈E,a e=0 ∨ K e=0) := by
  classical
  intro E t v H K
  let key : Fin m × Fin m → Finset (Fin m) := fun e => {e.1,e.2}
  let coef := fun e => 2*a e*K e
  have ord e (he : e∈E) : e.1<e.2 := (mem_filter.mp he).2
  have chr e (he : e∈E) z : cubeChi m (key e) z=cubeVal (z e.1)*cubeVal (z e.2) := by
    simp [key,cubeChi,(ord e he).ne]
  have size : (R.card:ℝ)≠0 := by exact_mod_cast ne.card_pos.ne'
  have unit z S i : v z S i^2=1 := by
    dsimp only [v]; rw [mul_pow]; simp only [sq,cubeVal_mul_self,cubeChi_mul_self,one_mul]
  have form z : H z=t+∑ e∈E,coef e*cubeChi m (key e) z := by
    dsimp only [H]; simp_rw [unit,mul_one,←show t=∑ i,d i from rfl,sum_add_distrib,
      sum_const,nsmul_eq_mul,add_div]
    rw [mul_div_cancel_left₀ _ size]; congr 1; simp_rw [mul_sum]; rw [sum_comm, sum_div]
    apply sum_congr rfl; intro e he; rw [chr e he]; dsimp only [coef,K,v]; field_simp
    simp only [mul_sum]; apply sum_congr rfl; intro S _; ring
  have mean e : (𝔼 z,cubeChi m (key e) z)=0 := by
    rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite,ite_eq_right (by simp [key]),zero_div]
  have orth e f : (𝔼 z,cubeChi m (key e) z*cubeChi m (key f) z)=
      if key e=key f then 1 else 0 := by
    rw [expect_eq_sum_div_two_pow,sum_cubeChi_mul_cubeChi_eq_ite]; split_ifs <;> simp
  have inj e (he : e∈E) f (hf : f∈E) : key e=key f ↔ e=f := by
    constructor
    · intro eq
      have h₁ : e.1=f.1 ∨ e.1=f.2 := by
        simpa [key] using (eq ▸ (show e.1∈key e by simp [key]) : e.1∈key f)
      have h₂ : e.2=f.1 ∨ e.2=f.2 := by
        simpa [key] using (eq ▸ (show e.2∈key e by simp [key]) : e.2∈key f)
      have := ord e he; have := ord f hf
      rcases h₁ with h|h <;> rcases h₂ with g|g <;> first | exact Prod.ext h g | omega
    · rintro rfl; rfl
  have centered z : H z-t=∑ e∈E,coef e*cubeChi m (key e) z := by rw [form]; ring
  have moment : (𝔼 z,(H z-t)^2)=∑ e∈E,4*(a e)^2*(K e)^2 := by
    simp_rw [centered,sq, sum_mul,mul_sum,expect_sum_comm]
    apply sum_congr rfl; intro e he
    have terms f (hf : f∈E) : (𝔼 z,(coef e*cubeChi m (key e) z)*(coef f*cubeChi m (key f) z))=
        if e=f then coef e^2 else 0 := by
      simp_rw [mul_mul_mul_comm (coef e) _ (coef f),←mul_expect,orth,inj e he f hf]
      split_ifs with eq
      · subst f; ring
      · ring
    rw [sum_congr rfl terms]; simp [he,coef]; ring
  refine ⟨?_,moment,⟨?_,?_⟩⟩
  · simp_rw [form,expect_add_distrib,Fintype.expect_const,expect_sum_comm,←mul_expect,
      mean,mul_zero,sum_const_zero,add_zero]
  · intro eq; simp_rw [eq,sub_self,zero_pow (by decide : 2≠0),Fintype.expect_const] at moment
    have z := (sum_eq_zero_iff_of_nonneg
      (show ∀ e∈E,0≤4*(a e)^2*(K e)^2 from fun _ _ => by positivity)).mp moment.symm
    intro e he; simpa using z e he
  · intro z u; rw [form]; have h e (he : e∈E) : coef e=0 := by
      rcases z e he with h|h <;> simp [coef,h]
    rw [sum_congr rfl (fun e he => show coef e*cubeChi m (key e) u=0 by rw [h e he,zero_mul])]; simp

end BooleanCube
