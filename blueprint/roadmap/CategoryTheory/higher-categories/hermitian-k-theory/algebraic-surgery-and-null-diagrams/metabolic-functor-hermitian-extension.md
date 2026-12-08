# The metabolic functor on hermitian categories

For a hermitian $\infty$-category $(\mathcal C,Q)$, let
$\mathrm{Met}_h(\mathcal C,Q)$ have underlying stable arrow category
$\operatorname{Ar}(\mathcal C)$ and quadratic structure

$$ (w\to x)\longmapsto \operatorname{fib}\bigl(Q(x)\to Q(w)\bigr). $$

This extends the metabolic construction from Poincaré to hermitian
$\infty$-categories and agrees with $\mathrm{Met}(\mathcal C,Q)$ as a hermitian
category when $(\mathcal C,Q)$ is Poincaré. In the ordinal diagram case used
in Corollary 2.4.9, for Poincaré $(\mathcal C,Q)$ and $n\ge0$ the comparison

$$\mathrm{Met}_h\bigl((\mathcal C,Q)^{\Delta^n}\bigr)
  \simeq \mathrm{Met}(\mathcal C,Q)^{\Delta^n}$$

is an equivalence of hermitian $\infty$-categories.

## Construction

Precompose $Q$ with the exact target and source evaluation functors and
form the pointwise fibre of the map induced by the arrow. This fibre is
quadratic. For the displayed ordinal diagram case, interchange the arrow
and $\Delta^n$ diagram variables and commute the fibre with the limit
defining the cotensor form. This gives the same quadratic functor on
both descriptions of the arrow diagram category.

## Depends on

- [Hermitian infinity-categories](../duality-and-forms/hermitian-infinity-category.md)
- [Limits and colimits of quadratic functors](../quadratic-structures/quadratic-functor-category-stability.md)
- [Cotensoring a hermitian category](../hermitian-diagrams-and-cobordism/hermitian-cotensor.md)
- [Exact-sequence projections and arrow rotation](../quadratic-proof-inputs/stable-exact-sequence-arrow-projections.md)
- [Metabolic Poincare categories](../metabolic-poincare-category.md)

## Expansion

1. Construct the actual stable arrow-category and pointwise fibre/restriction coherence; keep the distinction between a general hermitian cotensor and a Poincare category.

## Sources

- Calmès et al., *Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400 — [published edition](https://doi.org/10.4310/acta.2025.n235.n2.a1), the diagram-category calculation in the proof of Proposition 2.3.12 (p. 236), and Corollary 2.4.9 and its discussion of the hermitian extension (pp. 243–244). The corresponding locators in [arXiv:2009.07224v5](https://arxiv.org/abs/2009.07224v5) are the proof of Proposition 2.3.12, p. 52, and Corollary 2.4.9 and its discussion, p. 56.
- Calmès et al., *Hermitian K-theory for stable infinity-categories I: Foundations*, Selecta Mathematica 29 (2023), article 10 — [published edition](https://doi.org/10.1007/s00029-022-00758-2), Definition 2.3.5 for the arrow-category formula (p. 36 of [arXiv:2009.07223v3](https://arxiv.org/abs/2009.07223v3)).
