/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Every incident Walsh coefficient of an increasing sign rule is bounded by its singleton.**
On the uniform Boolean cube let $f$ take values $-1,1$ and increase with the bits
($\mathrm{false}<\mathrm{true}$). For $i\in S$ the magnitude of the $S$-coefficient is
at most the $i$-singleton coefficient, which equals the probability that flipping $i$
changes $f$. Thus a common upper bound on singleton magnitudes bounds every nonconstant
coefficient magnitude and every coordinate influence by the same number.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.5(h), p. 164, which asks to deduce regularity and small
influences of a monotone Boolean function from singleton regularity. The coefficient bound
separately at every incident coordinate and the simultaneous conclusion are proved here. -/
theorem monotone_walsh_regularity {n : ℕ} (f : BoolCube n → ℝ) (mon : Monotone f)
    (sign : ∀ x, f x = 1 ∨ f x = -1) :
    (∀ (S : Finset (Fin n)) (i : Fin n), i∈S →
      |boolFourierCoeff n f S| ≤ boolFourierCoeff n f {i}) ∧
      (∀ i : Fin n, boolInfluence f i=boolFourierCoeff n f {i}) ∧
      ∀ ε : ℝ, (∀ i : Fin n, |boolFourierCoeff n f {i}|≤ε) →
        (∀ S : Finset (Fin n), S.Nonempty → |boolFourierCoeff n f S|≤ε) ∧
        (∀ i : Fin n, boolInfluence f i≤ε) := by
  classical
  let d i x := (f x-f (flipCoord x i))/2
  have pos (x : BoolCube n) (i : Fin n) : d i x*cubeVal (x i)=|d i x| := by
    by_cases b : x i=true
    · have h : flipCoord x i ≤ x := by
        intro j; by_cases ij : j=i
        · subst j; simp [b]
        · rw [flipCoord_apply_of_ne x ij]
      have m := mon h; have t : 0≤d i x := by dsimp [d]; linarith
      simp [b,abs_of_nonneg t]
    · have h : x ≤ flipCoord x i := by
        intro j; by_cases ij : j=i
        · subst j; cases z : x i <;> simp_all
        · rw [flipCoord_apply_of_ne x ij]
      have m := mon h; have t : d i x≤0 := by dsimp [d]; linarith
      have z : x i=false := by cases e : x i <;> simp_all
      simp [z,abs_of_nonpos t]
  have der (S : Finset (Fin n)) (i : Fin n) (hi : i∈S) :
      boolFourierCoeff n f S=𝔼 x,d i x*cubeChi n S x := by
    simpa only [hi,ite_true,boolFourierCoeff_eq_expect] using
      (boolFourierCoeff_derivative f i S).symm
  have one (i : Fin n) : boolFourierCoeff n f {i}=𝔼 x,|d i x| := by
    rw [der _ i (mem_singleton_self i)]; simp [cubeChi,pos]
  have inc (S : Finset (Fin n)) (i : Fin n) (hi : i∈S) :
      |boolFourierCoeff n f S|≤boolFourierCoeff n f {i} := by
    rw [der S i hi,one,expect_eq_sum_div_two_pow,expect_eq_sum_div_two_pow,abs_div,
      abs_of_pos (by positivity : 0<(2:ℝ)^n)]; apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_sum_le_sum_abs ..).trans_eq
    apply sum_congr rfl; intro x _
    rw [abs_mul,show |cubeChi n S x|=1 by simp [cubeChi,abs_prod],mul_one]
  have infl i : boolInfluence f i=boolFourierCoeff n f {i} := by
    rw [one]; apply expect_congr rfl; intro x _; dsimp [d]
    rcases sign x with h|h <;> rcases sign (flipCoord x i) with t|t <;> norm_num [h,t]
  refine ⟨inc,infl,?_⟩; intro ε h; constructor
  · intro S ⟨i,hi⟩; exact (inc S i hi).trans ((le_abs_self _).trans (h i))
  · intro i; rw [infl]; exact (le_abs_self _).trans (h i)

end BooleanCube
