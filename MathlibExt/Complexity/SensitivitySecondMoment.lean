/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Second moment of pointwise sensitivity.**
Let $f:\{-1,1\}^n\to\{-1,1\}$. At a uniformly chosen input $x$, let $s_f(x)$ count the
coordinates whose flip changes $f(x)$. Then $\mathbb{E}_x[s_f(x)^2]=\sum_S |S|^2\widehat f(S)^2$,
where $S$ ranges over all subsets of coordinates and $\widehat f(S)$ is the uniform
Walsh coefficient.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §2.6, Exercise 2.20, p. 62, which asks to show this identity with
Proposition 2.37, pp. 51–52, as a hint; the proof is given here. -/
theorem sensitivity_second_moment {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (𝔼 x, (((univ.filter fun i => f (flipCoord x i) ≠ f x).card : ℝ)^2)) =
      ∑ S : Finset (Fin n), (S.card : ℝ)^2 * boolFourierCoeff n f S ^ 2 := by
  classical
  let L (x : BoolCube n) := ∑ i, (f x - f (flipCoord x i)) / 2
  have value x : L x = ((univ.filter fun i => f (flipCoord x i) ≠ f x).card : ℝ) * f x := by
    have step i : (f x - f (flipCoord x i)) / 2 =
        if f (flipCoord x i) ≠ f x then f x else 0 := by
      rcases hf x with a|a <;> rcases hf (flipCoord x i) with b|b <;> norm_num [a,b]
    simp only [L, step, ← sum_filter,sum_const,nsmul_eq_mul]
  have freq S : boolFourierCoeff n L S = (S.card : ℝ) * boolFourierCoeff n f S := by
    rw [boolFourierCoeff_eq_expect]; simp only [L,sum_mul,expect_sum_comm]
    simp_rw [← boolFourierCoeff_eq_expect,boolFourierCoeff_derivative,sum_ite_mem,univ_inter,
      sum_const,nsmul_eq_mul]
  calc _ = 𝔼 x, L x ^ 2 := expect_congr rfl fun x _ => by
           rw [value,mul_pow]; rcases hf x with a|a <;> simp [a]
       _ = _ := by rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [freq,mul_pow]

end BooleanCube
