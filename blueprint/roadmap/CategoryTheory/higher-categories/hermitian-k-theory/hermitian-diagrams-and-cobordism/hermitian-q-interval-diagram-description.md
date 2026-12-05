# The interval-diagram description of hermitian Q

Let $(\mathcal C,Q)$ be hermitian and let $n\ge0$. The hermitian category of interval diagrams $Q_n(\mathcal C,Q)$ is the full subcategory on the functors $F\colon\operatorname{TwAr}^{\mathrm r}([n])\to\mathcal C$ carrying interval squares to bicartesian squares, with form $F\mapsto\lim Q\circ F^{\mathrm{op}}$. Write $I_n\subseteq\operatorname{TwAr}^{\mathrm r}([n])$ for the subposet of intervals $(i\le j)$ with $j\le i+1$. Restriction gives the cotensor equivalence $Q_n(\mathcal C,Q)\simeq(\mathcal C,Q)^{I_n}$, with inverse right Kan extension. The inclusion of $I_n$ is final, its opposite is initial, and the corresponding form limits agree. The poset $I_n$ is the reverse face poset of the subdivided interval. For Poincaré $(\mathcal C,Q)$ this is the stage $Q_n(\mathcal C,Q)$ of the [hermitian $Q$-construction](../hermitian-q-construction.md).

## Proof sketch

The bicartesian interval-square condition is the pointwise right Kan extension condition along the adjacent-interval subposet. The comma diagram for a longer interval is the contractible subdivided interval. Finality and opposite initiality therefore identify the two contravariant form limits. At $n=0$ the poset is a point.

## Depends on

- [The hermitian Q-construction](../hermitian-q-construction.md)
- [Cotensoring a hermitian category](hermitian-cotensor.md)
- [Strongly finite infinity-categories](../stable-completions/strongly-finite-infinity-category.md)
- [Hermitian infinity-categories](../duality-and-forms/hermitian-infinity-category.md)

## Expansion

1. Describe the comma category over each interval as its adjacent-interval diagram.
2. Show that its right Kan comparisons are exactly the bicartesian-square tests.
3. Compare the two form limits along the opposite of the final inclusion.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1. — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Example 2.2.2(iv), pp. 45–46.
