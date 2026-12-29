# Solid almost modules over the plus ring modulo a pseudouniformizer

Let $p$ be a prime and let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$: here $A$ is a perfectoid Tate ring and $A^+\subseteq A$ is an open and integrally closed subring of power-bounded elements. Let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$. Then $R=A^+/\pi$ is a discrete ring. Let $A^{\circ\circ}\subseteq A^+$ be the ideal of topologically nilpotent elements of $A$. Module categories are derived $\infty$-categories, tensor products and complexes of maps $\operatorname{RHom}$ are derived, and condensed modules are the union, over all strong limit cardinals $\kappa$, of the $\kappa$-condensed ones, that is, of the module-valued contravariant functors on extremally disconnected profinite sets of cardinality less than $\kappa$ that take finite disjoint unions to products, embedded for larger $\kappa$ by left Kan extension.

For a profinite set $S=\varprojlim_iS_i$, written as a cofiltered limit of finite sets, put

$$
R_\square[S]=\varinjlim_{R'\to R}\varprojlim_iR'[S_i],
$$

where $R'\to R$ runs over the homomorphisms to $R$ from commutative $\mathbb Z$-algebras $R'$ of finite type, and $R'[S_i]$ is the free $R'$-module on $S_i$. The limits and the colimit are formed in condensed abelian groups. Let $R[S]$ be the free condensed $R$-module on $S$; the maps $S\to S_i$ induce a map $R[S]\to R_\square[S]$. A **solid $A^+/\pi$-module** is an object $M$ of the derived $\infty$-category of condensed $R$-modules such that the map

$$
\operatorname{RHom}_R(R_\square[S],M)\longrightarrow\operatorname{RHom}_R(R[S],M)
$$

induced by $R[S]\to R_\square[S]$ is an isomorphism for every extremally disconnected profinite set $S$. These objects form a full subcategory $\mathcal D_\square(A^+/\pi)$.

A map of solid $A^+/\pi$-modules is an **almost isomorphism** if every element of $A^{\circ\circ}$ acts as zero on all cohomology modules of its cofibre. The $\infty$-category $\mathcal D^a_\square(A^+/\pi)$ of **solid almost $A^+/\pi$-modules** is the localization of $\mathcal D_\square(A^+/\pi)$ at the almost isomorphisms. Write $M\mapsto M^a$ for the localization functor and $A^{+a}/\pi$ for the image of $R$. The solid tensor product makes both $\infty$-categories closed symmetric monoidal and stable, with units $R$ and $A^{+a}/\pi$, and $M\mapsto M^a$ is symmetric monoidal.

## Remarks

The source's claims beyond the statement above. For a fixed cut-off cardinal, replacing the compact generators by their completions, as in the definition of [modified solid almost $A^+$-modules](../solid-global-coefficients/local-solid-coefficients.md), changes nothing over a discrete ring such as $A^+/\pi$ (Anschütz and Mann, Lemma 2.9, p. 8), and $\mathcal D^a_\square(A^+/\pi)$ is the $\infty$-category of $A^+/\pi$-modules in $\mathcal D^a_{\hat\square}(A^+)$ (their Remark 4.5, p. 45).

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Stable $\infty$-categories with closed symmetric monoidal structures, and their localizations (statement prerequisite).
- Solid modules over a discrete ring, with the solid tensor product (statement prerequisite).
- Almost modules over $A^+$ with respect to the ideal $A^{\circ\circ}$, and the symmetric monoidal localization of solid modules at the almost isomorphisms (statement prerequisite).

## Depends on

- [Perfectoid Pair](../../complete-huber-pair-models/perfectoid-pair.md)
- [Powers tending to zero](../../../../Topology/topological-rings-fields/topologically-nilpotent-elements/powers-tending-to-zero.md)
- [Condensed modules over a ring: definition](../../../../CategoryTheory/condensed-mathematics/condensed-modules-over-a-ring/statement.md)
- [Stonean spaces](../../../../Topology/categorical-topology/category-of-stonean-spaces/stonean-spaces.md)
- [Extending free modules from finite sets](../../../../CategoryTheory/condensed-mathematics/solidity-test-for-condensed-modules/profinite-right-kan-extension.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Stable Verdier Quotient](../../../../Topology/not-yet-classified/bgtverdier-quotients/stable-verdier-quotient.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 2.1.1, p. 31 (condensed objects); Definition 2.2.5, p. 39, and Proposition 2.2.10, p. 41 (almost modules); Definition 2.3.1(c), p. 56, and Proposition 2.3.8(i), p. 60 (complete modules and their tensor product); Definition 2.3.25 and Proposition 2.3.26, p. 70, and Proposition 2.3.28(ii) and (iii), p. 71 (almost localization); Definitions 2.9.1 and 2.9.3, pp. 119–120, and Definition 2.9.9, p. 124 (solid modules over a discrete ring); Definition 3.1.2, p. 161 (solid almost $A^+/\pi$-modules). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- J. Anschütz and L. Mann, "Descent for solid quasi-coherent sheaves on perfectoid spaces", arXiv:2403.01951v2, 2024, <https://arxiv.org/abs/2403.01951v2>: Lemma 2.9, p. 8, and Remark 4.5, p. 45 (the claims under Remarks). J. Anschütz's publication list states that the paper was accepted in *Compositio* in 2026 (<https://janschuetz.perso.math.cnrs.fr/>, read 28 December 2026).
