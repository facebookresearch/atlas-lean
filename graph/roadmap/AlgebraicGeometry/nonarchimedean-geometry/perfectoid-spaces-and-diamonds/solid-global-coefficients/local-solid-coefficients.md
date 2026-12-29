# Modified solid almost modules over the plus ring of an affinoid perfectoid space

Let $p$ be a prime and let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$: here $A$ is a perfectoid Tate ring and $A^+\subseteq A$ is an open and integrally closed subring of power-bounded elements. Let $A^{\circ\circ}\subseteq A^+$ be the ideal of topologically nilpotent elements of $A$, and regard $A^+$ with its topology as a condensed ring. Fix a cut-off cardinal $\kappa$, that is, an uncountable strong limit cardinal of uncountable cofinality such that for every cardinal $\lambda<\kappa$ there is a strong limit cardinal $\kappa_\lambda<\kappa$ of cofinality larger than $\lambda$, and let all profinite sets have cardinality less than $\kappa$ and all condensed sets be $\kappa$-small, that is, sheaves on these profinite sets. Module categories are derived $\infty$-categories, and tensor products, quotients, limits and complexes of maps $\operatorname{RHom}$ are derived.

The $\infty$-category $\mathcal D^a_{\hat\square}(A^+)$ of **modified solid almost $A^+$-modules** is built in three steps.

1. *Solid modules.* For a profinite set $S=\varprojlim_iS_i$, written as a cofiltered limit of finite sets, put $\mathbb Z[T]_\square[S]=\varprojlim_i\mathbb Z[T][S_i]$, where $\mathbb Z[T][S_i]$ is the free $\mathbb Z[T]$-module on $S_i$ and the limit is formed in condensed $\mathbb Z[T]$-modules. Let $\mathbb Z[T][S]$ be the free condensed $\mathbb Z[T]$-module on $S$, with the map $\mathbb Z[T][S]\to\mathbb Z[T]_\square[S]$ induced by the maps $S\to S_i$. Let $\mathcal D_\square(A^+)$ be the full subcategory of the derived $\infty$-category of [modules over the condensed ring](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/sheaves-of-modules-over-a-ring-sheaf/statement.md) $A^+$ on the objects $M$ such that the map

    $$
    \operatorname{RHom}_{\mathbb Z[T]}(\mathbb Z[T]_\square[S],M)\longrightarrow\operatorname{RHom}_{\mathbb Z[T]}(\mathbb Z[T][S],M)
    $$

    is an isomorphism for every $a\in A^+$ and every extremally disconnected profinite set $S$, where $M$ is a $\mathbb Z[T]$-module through $T\mapsto a$.

2. *Completed generators.* Let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, and put $M^\wedge=\varprojlim_nM/\pi^n$. Let $\mathcal C$ be the smallest full subcategory of $\mathcal D_\square(A^+)$ that contains $P^\wedge$ for every compact object $P$ of $\mathcal D_\square(A^+)$ and is closed under finite limits, finite colimits and retracts. Let $\mathcal D_{\hat\square}(A^+)=\operatorname{Ind}(\mathcal C)$, the $\infty$-category obtained from $\mathcal C$ by freely adjoining filtered colimits. Write $\otimes$ for the solid tensor product of $\mathcal D_\square(A^+)$. The completed tensor product $(M,N)\mapsto(M\otimes N)^\wedge$ preserves $\mathcal C$ and extends uniquely to a symmetric monoidal structure on $\mathcal D_{\hat\square}(A^+)$ that preserves colimits in each variable. Through it the derived category of the underlying discrete ring of $A^+$ acts on $\mathcal D_{\hat\square}(A^+)$.

3. *Almost modules.* In the derived category of the underlying discrete ring of $A^+$, the multiplication $A^+/A^{\circ\circ}\otimes_{A^+}A^+/A^{\circ\circ}\to A^+/A^{\circ\circ}$ is an isomorphism, so $A^+/A^{\circ\circ}$ is an idempotent algebra. Its modules in $\mathcal D_{\hat\square}(A^+)$ are the objects $N$ for which $N\to A^+/A^{\circ\circ}\otimes_{A^+}N$ is an isomorphism, and $\mathcal D^a_{\hat\square}(A^+)$ is the quotient of $\mathcal D_{\hat\square}(A^+)$ by the full subcategory they form.

The result does not depend on the choice of $\pi$. The tensor product of step 2 passes to the quotient and makes $\mathcal D^a_{\hat\square}(A^+)$ a closed symmetric monoidal stable $\infty$-category.

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Closed symmetric monoidal structures on stable presentable $\infty$-categories, their extension to Ind-completions, and the symmetric monoidal quotient by the modules over an idempotent algebra (statement prerequisite).
- The derived $\infty$-category of modules over the condensed ring $A^+$, and the solid tensor product on $\mathcal D_\square(A^+)$ (statement prerequisite).
- Completion of solid $A^+$-modules along a pseudouniformizer, and the completed tensor product (statement prerequisite).
- Idempotence of $A^+/A^{\circ\circ}$ in the derived category of $A^+$-modules (statement prerequisite).

A good expansion gives each of the three steps a page of its own.

## Depends on

- [Perfectoid Pair](../../complete-huber-pair-models/perfectoid-pair.md)
- [Powers tending to zero](../../../../Topology/topological-rings-fields/topologically-nilpotent-elements/powers-tending-to-zero.md)
- [Condensed modules over a ring: definition](../../../../CategoryTheory/condensed-mathematics/condensed-modules-over-a-ring/statement.md)
- [Sheaves of modules over a ring sheaf — definition](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/sheaves-of-modules-over-a-ring-sheaf/statement.md)
- [Stonean spaces](../../../../Topology/categorical-topology/category-of-stonean-spaces/stonean-spaces.md)
- [Extending free modules from finite sets](../../../../CategoryTheory/condensed-mathematics/solidity-test-for-condensed-modules/profinite-right-kan-extension.md)
- [Solidity test for condensed modules](../../../../CategoryTheory/condensed-mathematics/solidity-test-for-condensed-modules/statement.md)
- [Integral Analytic Reflection](../solid-almost-coefficients/integral-analytic-reflection.md)
- [Completed Integral Compact Model](../solid-almost-coefficients/completed-integral-compact-model.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Compact Category](../../../../Topology/not-yet-classified/bgtind-kappa-models/compact-category.md)
- [Ind Omega Category](../../../../Topology/not-yet-classified/bgtind-kappa-models/ind-omega-category.md)
- [Stable Verdier Quotient](../../../../Topology/not-yet-classified/bgtverdier-quotients/stable-verdier-quotient.md)

## Sources

- J. Anschütz and L. Mann, "Descent for solid quasi-coherent sheaves on perfectoid spaces", arXiv:2403.01951v2, 2024, <https://arxiv.org/abs/2403.01951v2>: Section 1.2, p. 4 (cut-off cardinal); Section 2.1, p. 5 (solid modules relative to a set of elements); Lemma 2.2, p. 6 (independence of the ideal of definition); Definitions 2.3 and 2.4 and Lemma 2.5, pp. 6–7 (completed generators and tensor product); Lemma 2.35, p. 20 (quotients by idempotent algebras); Lemma 4.1, Definition 4.2 and Remark 4.3, p. 45 (almost modules). J. Anschütz's publication list states that the paper was accepted in *Compositio* in 2026 (<https://janschuetz.perso.math.cnrs.fr/>, read 28 December 2026).
- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 2.1.1(a) and Remark 2.1.2, p. 31 ($\kappa$-small condensed sets); Definition 2.2.5(d), p. 39 (free condensed modules); Definition 2.3.1(c), p. 56 (the condition on $M$); Definition 2.9.1(a), pp. 119–120 (the module $\mathbb Z[T]_\square[S]$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Lemma 4.1, p. 19 (cut-off cardinals). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
