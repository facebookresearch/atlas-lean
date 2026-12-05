# Realization of a bicartesian-fibration pullback

Let $\mathcal A\to\mathcal B$ be a bicartesian fibration of $\infty$-categories and $\mathcal B'\to\mathcal B$ any functor. Its pullback $\mathcal A'=\mathcal A\times_{\mathcal B}\mathcal B'$ induces a homotopy-cartesian square of groupoid completions with top row $|\mathcal A'|\to|\mathcal A|$ and bottom row $|\mathcal B'|\to|\mathcal B|$.

## Proof sketch

Cocartesian straightening of $A\to B$ has transition functors that admit adjoints, since the fibration is also cartesian. Adjoint functors induce equivalent groupoid realizations, so the realized diagram factors through |B|. Groupoid realization of its unstraightening is the corresponding space-valued unstraightening; base change then gives the homotopy pullback.

## Depends on

- [Cartesian fibration of quasi-categories](../../infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cartesian-fibration.md)
- [Cocartesian Fibration](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [Geometric realization of a simplicial object](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Expansion

1. Compare the groupoid completion of each pullback fibre with the realization of its cartesian and cocartesian transport, as in HTT Corollary 3.3.4.3. Use this comparison for the realization of the entire base-change square.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proof of Theorem 2.5.1, p. 60, using HTT Corollary 3.3.4.3.
