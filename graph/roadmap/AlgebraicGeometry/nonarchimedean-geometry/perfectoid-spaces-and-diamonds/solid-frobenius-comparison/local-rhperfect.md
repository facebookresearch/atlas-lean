# The local Riemann–Hilbert functor preserves perfect objects

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$ that is strictly totally disconnected, meaning that every étale cover of $X$ splits, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\mathbb F_p(X)$ be the ring of continuous maps from the underlying topological space $|X|$ of $X$ to the discrete space $\mathbb F_p$, and write $R=\mathbb F_p(X)$. Let $A^{\circ\circ}\subseteq A^+$ be the ideal of topologically nilpotent elements of $A$.

A [solid almost $A^+/\pi$-module](torsion-coefficients.md) $M$ is **weakly almost perfect** if for every $\varepsilon\in A^{\circ\circ}$ there are a perfect complex $P_\varepsilon$ of $A^+/\pi$-modules and maps $M\to P_\varepsilon^a\to M$ whose composite is multiplication by $\varepsilon$. A complex of modules over a ring is *perfect* if it is quasi-isomorphic to a bounded complex of finitely generated projective modules, and $P_\varepsilon^a$ is the solid almost module attached to $P_\varepsilon$, regarded as a [discrete solid module](discrete-unit-induction.md). A [$\varphi$-module](phi-enhancement.md) over $A^+/\pi$ is **perfect** if its underlying solid almost module is weakly almost perfect.

If $K$ is a perfect complex of $R$-modules, then its image $K\otimes_RA^{+a}/\pi$ under the [local Riemann–Hilbert functor](local-rh.md) is a perfect $\varphi$-module.

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Discrete modules as solid modules over the plus ring modulo a pseudouniformizer](discrete-unit-induction.md)
- [Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer](phi-enhancement.md)
- [The local Riemann–Hilbert functor modulo a pseudouniformizer](local-rh.md)
- [Strict Perfect Complex](../../../derived-algebraic-geometry/moduli-of-objects/classical-stacks-of-complexes-and-comparison/classical-complexes-source-models/strict-perfect-complex.md)
- [Is Etale](../perfectoid-untilting-sites/is-etale.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 2.2.26(b), p. 54, and Definition 3.7.1(c), p. 229 (weakly almost perfect modules); Definition 3.9.15, p. 253, with Definition 3.7.6(b), p. 232 (perfect $\varphi$-modules; by Lemma 3.7.9(ii), p. 233, and Proposition 3.7.5, p. 231, it is enough to test the condition on $X$ itself); Propositions 3.7.5, p. 231, and 3.9.8, p. 249 (the statement in characteristic $p$); Theorem 3.9.23, p. 256, with Lemma 3.9.18(iii), p. 254, Proposition 3.2.14, p. 178, and Lemma 3.2.12, p. 176 (untilts over $\mathbb Z_p$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 7.15, p. 36 (strictly totally disconnected spaces). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
