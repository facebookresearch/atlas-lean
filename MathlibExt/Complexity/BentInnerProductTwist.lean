/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Parity correlations of twisted inner product.** Let $x$ be $n$ uniform signs and let
$Y$ independently encode another $n$ uniform signs by their negative positions. For any
sign function $g$ on subsets, consider the truth table $f(x,Y)=\chi_Y(x)g(Y)$, where
$\chi_R$ multiplies the signs at positions in $R$. For all subsets $S,T$, the mean product
of $f$ with the parity $\chi_S(x)\chi_T(Y)$ is $2^{-n}g(S)\chi_T(S)$; subsets in character
arguments encode negative positions. Every parity thus has correlation magnitude $2^{-n}$,
the flat-spectrum property called bentness.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.3, Proposition 6.29, p. 152; Definition 6.26, p. 151. -/
theorem bent_inner_product_twist {n : ℕ} (g : Finset (Fin n) → ℝ) (hg : ∀ Y, g Y = 1 ∨ g Y = -1)
    (S T : Finset (Fin n)) :
    let bits := fun (Y : Finset (Fin n)) (i : Fin n) => decide (i ∉ Y)
    let f := fun x Y => cubeChi n Y x * g Y
    let coeff := 𝔼 Y, 𝔼 x, f x Y * (cubeChi n S x * cubeChi n T (bits Y))
    coeff = g S * cubeChi n T (bits S) / 2^n ∧ |coeff| = 1 / 2^n := by
  classical
  intro bits f coeff
  have inner Y : (𝔼 x, cubeChi n Y x * cubeChi n S x) = if Y = S then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_mul_cubeChi_eq_ite]
    by_cases e : Y = S <;> simp [e,BoolCube]
  have rearr Y x : f x Y * (cubeChi n S x * cubeChi n T (bits Y)) =
      (g Y * cubeChi n T (bits Y)) * (cubeChi n Y x * cubeChi n S x) := by dsimp only [f]; ring
  have e : coeff = g S * cubeChi n T (bits S) / 2^n := by
    dsimp only [coeff]; simp_rw [rearr, ← mul_expect,inner]
    rw [Fintype.expect_eq_sum_div_card]; simp [mul_ite]
  refine ⟨e,?_⟩; rw [e,abs_div,abs_mul]; rcases hg S with a|a <;>
    rcases cubeChi_eq_one_or_neg_one T (bits S) with b|b <;> simp [a,b]

end BooleanCube
