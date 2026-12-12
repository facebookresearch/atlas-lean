/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma triple {n : ℕ} (f : BoolCube n → ℝ) (r : ℝ) :
    (𝔼 x, 𝔼 y, f x * (f y * boolNoiseOp r f (cubeMul x y))) =
      ∑ S, r^S.card * boolFourierCoeff n f S^3 := by
  simp_rw [← mul_expect]; change (𝔼 x, f x * boolConv f (boolNoiseOp r f) x) = _
  rw [expect_mul_eq_sum_boolFourierCoeff_mul]; apply sum_congr rfl; intro S _
  rw [boolFourierCoeff_boolConv,boolFourierCoeff_boolNoiseOp]; ring

/-- **Soundness of the noisy odd XOR test.**
Let $f$ take only the signs $\pm1$ on the uniform $n$-bit cube. For $0\le\rho\le1$ draw
two independent inputs and a fair sign $b$. Multiply the inputs coordinatewise, multiply
all positions by $b$, and independently preserve each resulting bit with probability
$(1+\rho)/2$. Accept when the three queried signs multiply to $b$. A dictator is accepted
with probability $(1+\rho)/2$. If $\tau\ge0$ and at every coordinate $i$ the sum of
$\rho^{\max\{|S|-1,0\}}\widehat f(S)^2$ over sets containing $i$ is at most $\tau$, acceptance is
at most $(1+\sqrt\tau)/2$. Here $\widehat f(S)$ is the correlation with the product of the
coordinates in $S$; this sum is the stable influence of $i$.
Acceptance probability here means the closed form
$\tfrac12+\tfrac14\,\mathbb E_{x,y}\,g(x)\,g(y)\bigl(T_\rho g(x\circ y)-T_{-\rho}g(x\circ y)\bigr)$
for the tested $g$ (a dictator or $f$), with $x,y$ uniform and independent, where $x\circ y$ is
the coordinatewise product and $T_\sigma g(z)$ is the expected value of $g$ at a random copy of
$z$ in which each bit is independently kept with probability $(1+\sigma)/2$ and flipped otherwise.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.4, Theorem 7.42 and its proof, equations (7.4)–(7.6), pp. 192–195
(states it for $0<\rho<1$, as the noise parameter $1-\delta$ with $0<\delta<1$, and computes the
acceptance probability given each value of $b$, p. 194); the cases $\rho=0$ and $\rho=1$, and
the closed form as the average over $b$, are derived here. -/
theorem noisy_xor_stable_influence {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (ρ τ : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hτ : 0 ≤ τ) :
    let acc := fun g : BoolCube n → ℝ => 1/2 + (𝔼 x, 𝔼 y, g x * (g y *
      (boolNoiseOp ρ g (cubeMul x y) - boolNoiseOp (-ρ) g (cubeMul x y))))/4
    (∀ i : Fin n, acc (cubeChi n {i}) = (1+ρ)/2) ∧
      ((∀ i : Fin n, (∑ S : Finset (Fin n) with i ∈ S,
        ρ ^ (S.card - 1) * boolFourierCoeff n f S ^ 2) ≤ τ) → acc f ≤ (1 + Real.sqrt τ)/2) := by
  classical
  intro acc
  have formula (g : BoolCube n → ℝ) : acc g = 1/2 + (∑ S : Finset (Fin n) with Odd S.card,
      ρ^S.card * boolFourierCoeff n g S^3)/2 := by
    dsimp only [acc]; simp only [mul_sub,expect_sub_distrib,triple, ← sum_sub_distrib]
    rw [sum_filter]; have eq S : ρ^S.card * boolFourierCoeff n g S^3 -
        (-ρ)^S.card * boolFourierCoeff n g S^3 = 2 *
        (if Odd S.card then ρ^S.card * boolFourierCoeff n g S^3 else 0) := by
      rcases Nat.even_or_odd S.card with h|h
      · rw [h.neg_pow,ite_eq_right (Nat.not_odd_iff_even.mpr h)]; ring
      · rw [h.neg_pow,ite_eq_left h]; ring
    simp_rw [eq]; rw [← mul_sum]; ring
  refine ⟨?_,?_⟩
  · intro i; rw [formula]; simp [boolFourierCoeff_cubeChi]; ring
  intro small; rw [formula]; let c := boolFourierCoeff n f
  have unit : ∑ S, c S^2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have e x : f x^2 = 1 := by
      rcases hf x with h|h <;> norm_num [h]
    simp [e]
  have term (S : Finset (Fin n)) (odd : Odd S.card) : ρ^S.card * c S ≤ Real.sqrt τ := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show S ≠ ∅ by rintro rfl; simp at odd)
    have le := single_le_sum (s := univ.filter (fun T : Finset (Fin n) => i ∈ T))
      (f := fun T => ρ^(T.card-1)*c T^2) (fun T _ => mul_nonneg (pow_nonneg hρ.1 _) (sq_nonneg _))
      (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have pow := pow_le_pow_of_le_one hρ.1 hρ.2 (show S.card - 1 ≤ S.card * 2 by omega)
    have sq : (ρ^S.card * c S)^2 ≤ τ := by
      rw [mul_pow, ← pow_mul]; exact (mul_le_mul_of_nonneg_right pow (sq_nonneg _)).trans
        (le.trans (small i))
    nlinarith [Real.sq_sqrt hτ,Real.sqrt_nonneg τ]
  have le := sum_le_sum (s := univ.filter (fun S : Finset (Fin n) => Odd S.card))
    (fun S h => mul_le_mul_of_nonneg_right (term S (mem_filter.mp h).2) (sq_nonneg (c S)))
  have mass := sum_le_univ_sum_of_nonneg (s := univ.filter (fun S : Finset (Fin n) => Odd S.card))
    (fun S => sq_nonneg (c S)); rw [unit] at mass
  simp only [← mul_sum] at le; have norm S : ρ^S.card * c S * c S^2 = ρ^S.card * c S^3 := by ring
  simp_rw [norm] at le; change _ ≤ _; linarith [mul_le_mul_of_nonneg_left mass (Real.sqrt_nonneg τ)]

end BooleanCube
