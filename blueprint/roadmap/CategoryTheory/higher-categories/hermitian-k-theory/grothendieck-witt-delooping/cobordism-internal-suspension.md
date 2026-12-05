# Cobordism realization is internal suspension

Let $F\colon\mathrm{Cat}^{\mathrm p}_\infty\to\mathcal S$ be additive. In the $\infty$-category of additive functors, the square with top row $F\to|\operatorname{Cob}_F(-)_{0/}|$, bottom row $*\to|\operatorname{Cob}_F(-)|$, and vertical forgetful maps is cocartesian. It exhibits $|\operatorname{Cob}_F|$ as internal suspension. If $F$ is group-like the square is also cartesian, giving $F\simeq\Omega|\operatorname{Cob}_F|$.

## Proof sketch

For the cocartesian assertion, map the square into an arbitrary additive G and move $Q_{n}$ and $\operatorname{Null}_{n}$ across their left adjoints. The resulting degreewise dual-Q quotient sequence is split Poincaré–Verdier, so it becomes a fibre square after G; take limits over the simplicial index. For group-like F, the bar description makes $\operatorname{Cob}_{F}$ a groupoid and identifies its loop at zero with F. This supplies the cartesian assertion.

## Depends on

- [Additive and Verdier-localising hermitian invariants](../poincare-category-constructions/additive-hermitian-invariant.md)
- [The algebraic cobordism infinity-category](../hermitian-diagrams-and-cobordism/algebraic-cobordism-infinity-category.md)
- [Additivity of algebraic cobordism realization](../hermitian-additivity/algebraic-cobordism-additivity.md)
- [The dual hermitian Q-construction](dual-hermitian-q-adjunction.md)
- [The null and décalage splittings of Q](hermitian-q-null-decalage-splitting.md)

## Proof depends on

- [The bar description of group-like Q values](group-like-q-bar-description.md)

## Expansion

1. Describe the zero-under-cobordism construction and its contraction. Compute the internal pushout using the null and décalage decompositions, and use the bar pullback for group-like values.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Theorem 3.3.1 and its complete proof, pp. 79–82.
