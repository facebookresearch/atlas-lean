# v-hyperdescent for modified solid almost modules on perfectoid spaces

Let $p$ be a prime and fix a cut-off cardinal $\kappa$ as in the definition of [modified solid almost modules](local-solid-coefficients.md). A perfectoid space $X$ is *$\kappa$-small* if its underlying topological space $|X|$ and the ring $A$ of every open affinoid subspace $\operatorname{Spa}(A,A^+)\subseteq X$ have cardinality less than $\kappa$. Let $\mathrm{Perfd}$ be the category of $\kappa$-small perfectoid spaces over $\mathbb Z_p$ with the v-topology: a family $(f_i:Y_i\to X)_{i\in I}$ is a cover if for every quasicompact open $U\subseteq X$ there are a finite set $J\subseteq I$ and quasicompact opens $V_i\subseteq Y_i$ for $i\in J$ with $U=\bigcup_{i\in J}f_i(V_i)$.

There is a unique hypercomplete v-sheaf of $\infty$-categories

$$
\mathrm{Perfd}^{\mathrm{op}}\longrightarrow\mathrm{Cat}_\infty,\qquad X\longmapsto\mathcal D^a_{\hat\square}(\mathcal O_X^+),
$$

such that, compatibly with [pullback](local-solid-pullback.md),

$$
\mathcal D^a_{\hat\square}(\mathcal O_X^+)\simeq\mathcal D^a_{\hat\square}(A^+)
$$

for every affinoid perfectoid space $X=\operatorname{Spa}(A,A^+)$ in $\mathrm{Perfd}$ whose tilt $X^\flat$ admits a map of finite $\dim.\mathrm{trg}$ to a totally disconnected perfectoid space. The right-hand side is the $\infty$-category of [modified solid almost $A^+$-modules](local-solid-coefficients.md). The remaining terms have the following meaning.

- A functor $F$ on $\mathrm{Perfd}^{\mathrm{op}}$ is a *hypercomplete v-sheaf* if it takes disjoint unions to products and $F(X)\to\varprojlim_{[n]\in\Delta}F(Y_n)$ is an equivalence for every v-hypercover $Y_\bullet\to X$, that is, every augmented simplicial object for which the map from $Y_n$ to the $n$-th term of the $(n-1)$-coskeleton of $Y_\bullet\to X$ is a v-cover for all $n\ge0$.
- A perfectoid space is *totally disconnected* if it is quasicompact and quasiseparated and every open cover of it splits.
- For a map $g:X'\to Z$ of perfectoid spaces, $\dim.\mathrm{trg}\,g$ is the supremum over $x'\in X'$ of $d(C(x')/C(g(x')))$, where $C(-)$ is a completed algebraic closure of the completed residue field. For an extension $K\subseteq K'$ of complete algebraically closed nonarchimedean fields, $d(K'/K)$ is the least $n$ for which some complete algebraically closed nonarchimedean extension of $K'$ has a dense subfield that contains $K$ and has transcendence degree $n$ over $K$, and it is $\infty$ if there is no such $n$.

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Perfectoid spaces over $\mathbb Z_p$ that need not be affinoid, and the v-topology on them (statement prerequisite).
- Hypercomplete sheaves with values in $\infty$-categories (statement prerequisite).
- For a cartesian square of affinoid perfectoid spaces, the almost isomorphism between the solid tensor product of the plus rings and the plus ring of the fibre product (proof prerequisite; Anschütz and Mann, Lemma 4.6).
- Descent of modified solid almost modules along v-covers of totally disconnected spaces (proof prerequisite; Anschütz and Mann, Theorem 2.30 and Proposition 4.9).
- For $X$ as in the statement, the identification of the value on $X$ of the v-sheaf modulo a pseudouniformizer $\pi$ with the [solid almost $A^+/\pi$-modules](../solid-frobenius-comparison/torsion-coefficients.md), and the criterion that deduces the integral statement from it (proof prerequisite; Mann, Theorem 3.5.21, for $p$-bounded $X$; Anschütz and Mann, Lemma 3.12 and Proposition 4.24, by which $X$ is $p$-bounded, and Lemma 4.15 and Corollary 4.30).

## Depends on

- [Modified solid almost modules over the plus ring of an affinoid perfectoid space](local-solid-coefficients.md)
- [Base change of modified solid almost modules along a map of affinoid perfectoid spaces](local-solid-pullback.md)
- [Affine Untilting](../affine-untilting-geometry/affine-untilting.md)
- [Is Original VCover](../affine-untilting-geometry/is-original-vcover.md)
- [Original VTopology](../affine-untilting-geometry/original-vtopology.md)
- [Hypercover](../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-hypercover-models/hypercover.md)
- [Categorical Limit](../../../../CategoryTheory/not-yet-classified/categorical-coefficient-limits/categorical-limit.md)
- [Has Bounded Totally Disconnected Map](../perfectoid-geometric-bounds/has-bounded-totally-disconnected-map.md)
- [Is Totally Disconnected](../perfectoid-geometric-bounds/is-totally-disconnected.md)

## Proof depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](../solid-frobenius-comparison/torsion-coefficients.md)

## Sources

- J. Anschütz and L. Mann, "Descent for solid quasi-coherent sheaves on perfectoid spaces", arXiv:2403.01951v2, 2024, <https://arxiv.org/abs/2403.01951v2>: Section 1.2, p. 4 (cut-off cardinal); Theorem 1.1, p. 2, with Theorem 4.7, p. 46, and Theorem 4.31, p. 65 (the statement). J. Anschütz's publication list states that the paper was accepted in *Compositio* in 2026 (<https://janschuetz.perso.math.cnrs.fr/>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 4.2, p. 20 ($\kappa$-small spaces); Definition 7.1, p. 29 (totally disconnected spaces); Definition 8.1(iii), p. 39 (v-topology); Definition 21.2, p. 122, and Definition 21.5 with the paragraph before it, p. 123 (dim.trg). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition A.3.5, p. 284, and Definition A.3.15 and Proposition A.3.16, p. 287 (hypercomplete sheaves and hypercovers); Theorem 3.5.21, p. 214. L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
