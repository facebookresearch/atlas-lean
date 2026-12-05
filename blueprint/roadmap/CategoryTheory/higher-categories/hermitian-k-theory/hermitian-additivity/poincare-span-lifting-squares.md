# Split Poincaré lifting squares for spans

For a split Poincaré–Verdier projection $p\colon(\mathcal D,\Phi)\to(\mathcal E,\Psi)$, the square with top row $\mathcal C_p\to\mathcal D$ and bottom row $Q_1(\mathcal E)\to\mathcal E$, using the endpoint $d_1$, is split Poincaré–Verdier. So is the composition square with top row $\mathcal C_p\times_{Q_1(\mathcal D)}Q_2(\mathcal D)\to\mathcal C_p\times_{\mathcal D}Q_1(\mathcal D)$ and bottom row $Q_2(\mathcal E)\to Q_1(\mathcal E)\times_{\mathcal E}Q_1(\mathcal E)$. The source pullback uses $d_2$ and the target pullbacks use $d_1$.

## Proof sketch

The first square factors through Cart(p) and is obtained by the arrow comparison pullbacks. For the second, filter the interval diagram by adding its four missing outer-horn relations. Each step is a base change of a cartesian or cocartesian arrow comparison. Pasting gives the pullback, and the vertical projection is a base change of $Q_{1}(p)$. The strong finite-diagram preservation theorem gives the split Poincaré–Verdier property.

## Depends on

- [The Poincaré category of lifting spans](poincare-cocartesian-span-category.md)
- [Hermitian comparisons for cartesian arrow lifts](hermitian-cartesian-arrow-comparisons.md)
- [Strongly finite diagrams preserve Poincaré–Verdier sequences](strongly-finite-diagrams-poincare-verdier.md)
- [Poincaré stages and transition maps of hermitian Q](../hermitian-diagrams-and-cobordism/hermitian-q-poincare-stages.md)

## Proof depends on

- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)
- [The split Poincaré–Verdier criterion](../poincare-verdier-sequences/split-poincare-verdier-criterion.md)

## Expansion

1. Identify the one-arrow lift from the adjoints and paste the corresponding two-arrow horn squares. Check compatibility of the split sections with the endpoint maps and the restricted Poincaré structures.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 2.6.7 with full proof, pp. 64–65.
