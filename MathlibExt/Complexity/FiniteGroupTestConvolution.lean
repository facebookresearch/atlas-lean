/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators ComplexConjugate

/-- **Convolving tests on a finite group multiplies their character coefficients.**
Let two complex scores be defined on the same finite abelian group. Normalize every sum
by the group order. The convolution at $x$ averages $f(y)g(x-y)$ over $y$. For any
complex character, the coefficient of this convolution is the product of the two score
coefficients, where a coefficient is the mean score times the conjugate character.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 8.60, p. 229. -/
theorem finite_group_test_convolution {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (χ : AddChar G ℂ) :
    let c := fun h : G → ℂ => 𝔼 x, h x * conj (χ x)
    c (fun x => 𝔼 y, f y * g (x - y)) = c f * c g := by
  intro c; dsimp only [c]; simp_rw [expect_mul]; rw [expect_comm]
  apply expect_congr rfl; intro y _
  have shift := Fintype.expect_equiv (Equiv.addRight y) (fun z => f y*g z*conj (χ (z+y)))
    (fun x => f y*g (x-y)*conj (χ x)) (by intro z; simp)
  rw [← shift]; simp only [AddChar.map_add_eq_mul,map_mul]; rw [mul_expect]
  apply expect_congr rfl; intro x _; ring

end MathlibExt.Complexity
