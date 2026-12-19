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

/-- **Convolution theorem on a finite abelian group.**
Let $G$ be a finite abelian group and $f, g : G \to \mathbb{C}$. Write
$\hat h(\chi) = \mathbb{E}_{x}[h(x)\overline{\chi(x)}]$ for an additive character
$\chi : G \to \mathbb{C}$ and $(f * g)(x) = \mathbb{E}_{y}[f(y)\,g(x-y)]$, where $\mathbb{E}$ is
the uniform average over $G$. Then $\widehat{f*g}(\chi) = \hat f(\chi)\,\hat g(\chi)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 8.60, p. 229. -/
theorem expect_conv_mul_conj_addChar {G : Type*} [AddCommGroup G] [Fintype G]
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
