# Modified solid almost modules on untilted small v-stacks

Let $p$ be a prime, and let $\kappa$ and the category $\mathrm{Perfd}$ of $\kappa$-small perfectoid spaces over $\mathbb Z_p$, with the v-topology, be as in the definition of the [v-sheaf of modified solid almost modules](global-solid-coefficients.md). An **untilted small v-stack** is a v-stack $X$ of groupoids on $\mathrm{Perfd}$ that receives a surjection $Y\to X$ from a perfectoid space $Y$ such that $Y\times_XY$ is a v-sheaf which itself receives a surjection from a perfectoid space. By tilting, this is the same as a small v-stack on perfectoid spaces of characteristic $p$ together with a map to $\operatorname{Spd}\mathbb Z_p$, the v-sheaf that sends a perfectoid space $S$ of characteristic $p$ to the set of isomorphism classes of its untilts, that is, of pairs of a perfectoid space $S^\sharp$ over $\mathbb Z_p$ and an isomorphism $(S^\sharp)^\flat\simeq S$.

The $\infty$-category $\mathcal D^a_{\hat\square}(\mathcal O_X^+)$ of **modified solid almost $\mathcal O_X^+$-modules** on an untilted small v-stack $X$ is the limit

$$
\mathcal D^a_{\hat\square}(\mathcal O_X^+)=\varprojlim_{Y\to X}\mathcal D^a_{\hat\square}(\mathcal O_Y^+)
$$

over all maps to $X$ from perfectoid spaces $Y\in\mathrm{Perfd}$, with the pullback functors of the v-sheaf $Y\mapsto\mathcal D^a_{\hat\square}(\mathcal O_Y^+)$ on $\mathrm{Perfd}$ as transition maps.

## Remarks

The source's claims beyond the statement above. The functor $X\mapsto\mathcal D^a_{\hat\square}(\mathcal O_X^+)$ is the unique hypercomplete v-sheaf of $\infty$-categories on untilted small v-stacks that restricts to the given one on $\mathrm{Perfd}$ (Anschütz and Mann, Definition 4.13(b), p. 51; Mann, Proposition A.3.11(i), p. 286). In particular, for every v-hypercover $Y_\bullet\to X$ by perfectoid spaces,

$$
\mathcal D^a_{\hat\square}(\mathcal O_X^+)\simeq\varprojlim_{[n]\in\Delta}\mathcal D^a_{\hat\square}(\mathcal O_{Y_n}^+).
$$

A map $f:X'\to X$ of untilted small v-stacks has a pullback functor $f^*:\mathcal D^a_{\hat\square}(\mathcal O_X^+)\to\mathcal D^a_{\hat\square}(\mathcal O_{X'}^+)$, the restriction map of this sheaf, and $f^*$ has a right adjoint $f_*$ (Anschütz and Mann, Definition 4.13(c) with footnote 17, p. 51).

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Small v-stacks on perfectoid spaces over $\mathbb Z_p$ (statement prerequisite).

## Depends on

- [v-hyperdescent for modified solid almost modules on perfectoid spaces](global-solid-coefficients.md)
- [Perfd VStack](../perfectoid-vstack-sites/perfd-vstack.md)
- [Categorical Limit](../../../../CategoryTheory/not-yet-classified/categorical-coefficient-limits/categorical-limit.md)

## Sources

- J. Anschütz and L. Mann, "Descent for solid quasi-coherent sheaves on perfectoid spaces", arXiv:2403.01951v2, 2024, <https://arxiv.org/abs/2403.01951v2>: Definition 4.13(a)–(c) with footnote 17, p. 51. J. Anschütz's publication list states that the paper was accepted in *Compositio* in 2026 (<https://janschuetz.perso.math.cnrs.fr/>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 12.1, p. 69, and Definition 12.4, p. 70 (small v-sheaves and small v-stacks); Lemma 15.1(i), p. 89 ($\operatorname{Spd}\mathbb Z_p$). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition A.3.5, p. 284 (hypercomplete sheaves); Definition A.3.10 and Proposition A.3.11(i), p. 286 (extension from a basis by limits). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
