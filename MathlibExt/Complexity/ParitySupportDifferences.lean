/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff

private lemma multiply_char {n : ℕ} (A B : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n (A ∆ B) x = cubeChi n A x * cubeChi n B x := by
  have form T : cubeChi n T x = ∏ i, if i ∈ T then cubeVal (x i) else 1 := by
    rw [← prod_filter]; simp [cubeChi]
  rw [form,form,form, ← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [mem_symmDiff,a,b]

/-- **Every pair difference in a Boolean Fourier support repeats.**
Let $F$ be the nonzero Fourier support of any sign labeling of the uniform $n$-bit cube.
For distinct $S,T$ in $F$, two further distinct members $U,V$ of $F$, both outside
$\{S,T\}$, satisfy $U\mathbin\triangle V=S\mathbin\triangle T$. Here the triangle denotes
symmetric difference of coordinate sets. Thus a proposed list of nonzero parities that has
a uniquely represented nonempty pair difference cannot be the exact spectrum of a Boolean
sign oracle. In particular the support cannot have cardinality two or three.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 1.1, p. 22, gives the Fourier expansion. Exercise 3.32(c), p. 89,
asks for exclusions among the possible support sizes of sign functions. The
repeated-difference obstruction for every pair in the support is proved here. -/
theorem parity_support_differences {n : ℕ} (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) :
    let F := univ.filter fun S => boolFourierCoeff n f S ≠ 0
    ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ∃ U ∈ F, ∃ V ∈ F,
      U ≠ S ∧ U ≠ T ∧ V ≠ S ∧ V ≠ T ∧ U ≠ V ∧ U ∆ V = S ∆ T := by
  classical
  intro F S hS T hT ne
  let a := boolFourierCoeff n f; let D := S ∆ T
  have d0 : D ≠ ∅ := by simpa [D] using ne
  have sm (U : Finset (Fin n)) : boolFourierCoeff n (fun x => f x*cubeChi n D x) U = a (U ∆ D) := by
    simp only [boolFourierCoeff_eq_expect,a,multiply_char]; apply expect_congr rfl; intros; ring
  have zero : (∑ U, a U*a (U ∆ D)) = 0 := by
    have p := expect_mul_eq_sum_boolFourierCoeff_mul f (fun x => f x*cubeChi n D x)
    simp only [sm] at p; rw [← p]
    have cancel x : f x*(f x*cubeChi n D x) = cubeChi n D x := by
      rcases sign x with e|e <;> simp [e]
    simp_rw [cancel]; rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_eq_ite]; simp [d0]
  have st : S ∆ D = T := symmDiff_symmDiff_cancel_left ..
  have ts : T ∆ D = S := by rw [show D=T ∆ S from symmDiff_comm ..,symmDiff_symmDiff_cancel_left]
  have ex : ∃ U, U ≠ S ∧ U ≠ T ∧ a U*a (U ∆ D) ≠ 0 := by
    by_contra! no
    rw [← add_sum_erase univ (fun U => a U*a (U ∆ D)) (mem_univ S),
      ← add_sum_erase _ _ (show T ∈ univ.erase S by simp [Ne.symm ne]),sum_eq_zero
        (fun U h => no U (ne_of_mem_erase (mem_erase.mp h).2) (ne_of_mem_erase h)),st,ts] at zero
    have nz := mul_ne_zero (mem_filter.mp hS).2 (mem_filter.mp hT).2
    apply nz; change a S*a T = 0; linarith only [zero,mul_comm (a T) (a S)]
  obtain ⟨U,us,ut,h⟩ := ex
  have back : U ∆ D ∆ D = U := symmDiff_symmDiff_cancel_right ..
  refine ⟨U,mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul h⟩,
    U ∆ D,mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul h⟩,us,ut,?_,?_,?_,?_⟩
  · intro e; rw [e,st] at back; exact ut back.symm
  · intro e; rw [e,ts] at back; exact us back.symm
  · intro e; have z := congrArg (fun A => U ∆ A) e
    exact d0 (by simpa using z.symm)
  · exact symmDiff_symmDiff_cancel_left ..

end BooleanCube
