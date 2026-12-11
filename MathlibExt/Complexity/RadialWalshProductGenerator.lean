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
open scoped BigOperators symmDiff

/-- **A bivariate kernel linearizes products of the radial Walsh generating functions.**
Weight the character of label $A$ by $s^{|A|}$ and sum, and do the same at $t$. The
coefficient at $U$ of the pointwise product is $(s+t)^{|U|}(1+st)^{n-|U|}$. It is also
the sum of $s^{|A|}t^{|B|}$ over $A\triangle B=U$. Both descriptions allow all real
parameters, even when $1+st=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.28, p. 137, defines the level sums of Walsh characters and
asks for their single-variable Krawtchouk generating function. The two-variable multiplication
formula, which generates the coefficients for all products of levels at once, is proved here and
not attributed to the exercise. -/
theorem radial_walsh_product_generator (n : ℕ) (s t : ℝ) (U : Finset (Fin n)) :
    let K := fun (a : ℝ) x => ∑ A : Finset (Fin n),a^A.card*cubeChi n A x
    let r := (s+t)^U.card*(1+s*t)^(n-U.card)
    boolFourierCoeff n (fun x => K s x*K t x) U=r ∧
      (∑ A : Finset (Fin n),∑ B : Finset (Fin n),if A ∆ B=U then s^A.card*t^B.card else 0)=r := by
  classical
  intro K r
  have form a x : K a x=∏ i : Fin n,(1+a*cubeVal (x i)) := by
    dsimp only [K]; rw [prod_one_add,powerset_univ]; apply sum_congr rfl; intro A _
    simp [prod_mul_distrib,cubeChi]
  have gen x : K s x*K t x=∑ A : Finset (Fin n),
      ((s+t)^A.card*(1+s*t)^(n-A.card))*cubeChi n A x := by
    rw [form,form,←prod_mul_distrib]; have q i : (1+s*cubeVal (x i))*(1+t*cubeVal (x i))=
        (s+t)*cubeVal (x i)+(1+s*t) := by cases x i <;> simp <;> ring
    simp_rw [q]; rw [prod_add,powerset_univ]; apply sum_congr rfl; intro A _
    simp [prod_mul_distrib,cubeChi,card_sdiff_of_subset (subset_univ A)]; ring
  have cf : boolFourierCoeff n (fun x => K s x*K t x) U=r := by
    rw [funext gen,boolFourierCoeff_sum_mul_cubeChi]
  have chi A B x : cubeChi n A x*cubeChi n B x=cubeChi n (A ∆ B) x := by
    have e T : cubeChi n T x=∏ i,if i∈T then cubeVal (x i) else 1 := by simp [cubeChi]
    simp_rw [e]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases l : i∈A <;> by_cases h : i∈B <;> simp [l,h,mem_symmDiff]
  have expand x : K s x*K t x=∑ A : Finset (Fin n),∑ B : Finset (Fin n),
      (s^A.card*t^B.card)*cubeChi n (A ∆ B) x := by
    dsimp only [K]; simp_rw [sum_mul,mul_sum]; apply sum_congr rfl; intro A _
    apply sum_congr rfl; intro B _; rw [←chi]; ring
  refine ⟨cf,?_⟩; rw [←cf,funext expand,boolFourierCoeff_eq_expect]
  simp_rw [sum_mul,expect_sum_comm,mul_assoc,←mul_expect,←boolFourierCoeff_eq_expect,
    boolFourierCoeff_cubeChi]; simp [mul_ite]

end BooleanCube
