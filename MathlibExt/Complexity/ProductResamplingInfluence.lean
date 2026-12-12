/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private lemma fiber {A : Type*} [Fintype A] (π h : A → ℝ) (mass : ∑ a, π a = 1) :
    let m := ∑ a,π a*h a
    (∑ a,π a*(h a-m)^2) = (∑ a,π a*h a^2)-m^2 := by
  intro m
  have E a : π a*(h a-m)^2 = π a*h a^2-(π a*h a)*(2*m)+π a*m^2 := by ring
  simp only [E,sum_add_distrib,sum_sub_distrib, ← sum_mul,mass,one_mul]; dsimp only [m]; ring

private lemma sign_fiber {A : Type*} [Fintype A] (π h : A → ℝ) (nn : ∀ a, 0 ≤ π a)
    (mass : ∑ a, π a = 1) (hs : ∀ a, h a = 1 ∨ h a = -1) :
    let m := ∑ a,π a*h a
    (∑ a,π a*|h a-m|)=1-m^2 ∧
      2*(∑ a,π a*∑ b,π b*(if h a=h b then 0 else 1))=1-m^2 := by
  classical
  intro m
  have bound : |m|≤1 := by
    apply (abs_sum_le_sum_abs ..).trans_eq; rw [← mass]; apply sum_congr rfl; intro a _
    rcases hs a with u|u <;> simp [u,abs_of_nonneg (nn a)]
  have term a : |h a-m|=1-h a*m := by
    rcases hs a with u|u
    · rw [u,abs_of_nonneg (by linarith [(abs_le.mp bound).2])]; ring
    · rw [u,abs_of_nonpos (by linarith [(abs_le.mp bound).1])]; ring
  have pair a b : (if h a=h b then (0:ℝ) else 1)=(1-h a*h b)/2 := by
    rcases hs a with u|u <;> rcases hs b with v|v <;> norm_num [u,v]
  have avg a : (∑ b,π b*(if h a=h b then (0:ℝ) else 1))=(1-h a*m)/2 := by
    simp_rw [pair,mul_div_assoc',mul_sub,mul_one,
      show ∀ b,π b*(h a*h b)=h a*(π b*h b) by intro b; ring]
    rw [← sum_div,sum_sub_distrib, ← mul_sum,mass]
  have total : (∑ a,π a*(1-h a*m))=1-m^2 := by
    simp_rw [mul_sub,mul_one, ← mul_assoc]; rw [sum_sub_distrib, ← sum_mul,mass]
    change 1-m*m=_; ring
  constructor
  · simpa only [term] using total
  · simp_rw [avg, ← mul_div_assoc]; rw [← sum_div,total]; ring

/-- **Influence as average variance along a queried coordinate.**
Let a word have independent coordinates with the same full-support law $\pi$ on a finite alphabet.
Distinguish one coordinate, writing $x$ for the others and $a$ for its symbol. For a real
response $f(x,a)$ let $m(x)$ be the mean over $a$. Its influence, the mean squared
residual $f(x,a)-m(x)$, equals the mean over $x$ of the variance on that fiber. If the
response always takes signs, the influence also equals the mean absolute residual and
twice the probability that independently resampling $a$ changes the answer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214. -/
theorem product_resampling_influence {A : Type*} [Fintype A] (π : A → ℝ) (hn : ∀ a, 0 < π a)
    (mass : ∑ a, π a = 1) (n : ℕ) (f : (Fin n → A) → A → ℝ) :
    let w := fun x : Fin n → A => ∏ i,π (x i)
    let m := fun x => ∑ a,π a*f x a
    let I := ∑ x,w x*∑ a,π a*(f x a-m x)^2
    I=(∑ x,w x*((∑ a,π a*f x a^2)-m x^2)) ∧
      ((∀ x a,f x a=1 ∨ f x a= -1) → I=(∑ x,w x*∑ a,π a*|f x a-m x|) ∧
        I=2*(∑ x,w x*∑ a,π a*∑ b,π b*(if f x a=f x b then 0 else 1))) := by
  classical
  intro w m I
  have eq x : (∑ a,π a*(f x a-m x)^2)=(∑ a,π a*f x a^2)-m x^2 := fiber π (f x) mass
  refine ⟨sum_congr rfl fun x _ => congrArg (w x*·) (eq x),?_⟩; intro sign
  have sq x : (∑ a,π a*f x a^2)=1 := by
    rw [← mass]; apply sum_congr rfl; intro a _; rcases sign x a with h|h <;> simp [h]
  have h x := sign_fiber π (f x) (fun a => (hn a).le) mass (sign x)
  constructor
  · apply sum_congr rfl; intro x _; rw [eq,sq]; exact congrArg (w x*·) (h x).1.symm
  · rw [mul_sum]; apply sum_congr rfl; intro x _; rw [eq,sq, ← (h x).2]; ring

end MathlibExt.Complexity
