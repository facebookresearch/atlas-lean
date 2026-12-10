/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
@[expose] public section

/-!
# The long exact sequence of Tate cohomology

Let `G` be a finite group, `R` a commutative ring and `0 ⟶ A ⟶ B ⟶ C ⟶ 0` a short exact
sequence in `Rep R G`. Mathlib gives the connecting map `TateCohomology.δ` and exactness at
`Ĥⁿ(G, C)` (`TateCohomology.exact₃`) and at `Ĥⁿ⁺¹(G, A)` (`TateCohomology.exact₁`). This file
adds exactness at `Ĥⁿ(G, B)` (`TateCohomology.exact₂`) and states the whole long exact sequence
(`TateCohomology.longExactSequence`).
-/

universe u

namespace TateCohomology

open CategoryTheory

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- **Exactness of Tate cohomology at the middle term.** Let $G$ be a finite group, $R$ a
commutative ring and $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ a short exact sequence of
$R$-linear representations of $G$. Then for every integer $n$ the sequence
$\hat H^n(G, A) \xrightarrow{f_*} \hat H^n(G, B) \xrightarrow{g_*} \hat H^n(G, C)$ of the maps
that $f$ and $g$ induce on Tate cohomology is exact.

This is part of the long exact Tate cohomology sequence of Neukirch–Schmidt–Wingberg, *Cohomology
of Number Fields*, Chapter I, §3, the remark after Theorem (1.3.2), and of Sharifi, *Group and
Galois Cohomology*, Theorem 1.6.6, stated there for $G$-modules ($R = \mathbb{Z}$); the case of a
general commutative ring $R$ is derived here. -/
theorem exact₂ {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk ((tateCohomologyFunctor n).map S.f) ((tateCohomologyFunctor n).map S.g)
      (by
        rw [← Functor.map_comp, S.zero]
        simp only [tateCohomologyFunctor, Functor.comp_map, tateComplexFunctor_map,
          tateComplex.map_zero]
        exact Functor.map_zero _ _ _)).Exact :=
  (map_tateComplexFunctor_shortExact hS).homology_exact₂ n

/-- **The long exact Tate cohomology sequence of a finite group.** Let $G$ be a finite group,
$R$ a commutative ring and $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ a short exact
sequence of $R$-linear representations of $G$ (for $R = \mathbb{Z}$, of $G$-modules). For every
integer $n$ let $\delta \colon \hat H^n(G, C) \to \hat H^{n+1}(G, A)$ be the connecting
homomorphism of the short exact sequence of Tate complexes, the complete complexes, in all
degrees $n \in \mathbb{Z}$, obtained by joining the inhomogeneous chains and cochains of $G$ by
the norm map, whose cohomology in degree $n$ is the Tate cohomology group $\hat H^n(G, -)$. Then
the sequence, unbounded in both directions,

$$\cdots \to \hat H^n(G, A) \xrightarrow{f_*} \hat H^n(G, B) \xrightarrow{g_*} \hat H^n(G, C)
\xrightarrow{\delta} \hat H^{n+1}(G, A) \to \cdots \qquad (n \in \mathbb{Z})$$

is exact: for every integer $n$ it is exact at $\hat H^n(G, B)$, at $\hat H^n(G, C)$ and at
$\hat H^{n+1}(G, A)$.

Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Chapter I, §3, the remark after
Theorem (1.3.2); Sharifi, *Group and Galois Cohomology*, Theorem 1.6.6; Milne, *Arithmetic
Duality Theorems*, Chapter I, §0. The sources state it for $G$-modules ($R = \mathbb{Z}$); the
case of a general commutative ring $R$ is derived here. -/
theorem longExactSequence {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    ∀ n : ℤ,
      (ShortComplex.mk ((tateCohomologyFunctor n).map S.f) ((tateCohomologyFunctor n).map S.g)
        (by
          rw [← Functor.map_comp, S.zero]
          simp only [tateCohomologyFunctor, Functor.comp_map, tateComplexFunctor_map,
            tateComplex.map_zero]
          exact Functor.map_zero _ _ _)).Exact ∧
      (ShortComplex.mk _ _ (map_δ hS n)).Exact ∧
      (ShortComplex.mk _ _ (δ_map hS n)).Exact :=
  fun n ↦ ⟨exact₂ hS n, exact₃ hS n, exact₁ hS n⟩

end TateCohomology
