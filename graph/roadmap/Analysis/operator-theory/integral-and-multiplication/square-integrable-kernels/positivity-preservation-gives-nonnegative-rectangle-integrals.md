# For a positivity-preserving bounded operator on $L^2(\mathbb R^n)$ represented by a locally integrable kernel on bounded compactly supported inputs, the kernel has a real nonnegative integral over every product of bounded measurable sets

Let $n\ge1$, let $T$ be a bounded operator on complex $L^2(\mathbb R^n)$ with Lebesgue measure, and let $K:\mathbb R^n\times\mathbb R^n\to\mathbb C$ be locally integrable for product Lebesgue measure. Assume that for every bounded measurable $f$ vanishing outside a bounded set, $(Tf)(x)=\int K(x,y)f(y)\,dy$ for almost every $x$. The inner product is linear in the second entry.

**Lemma.** If $T$ preserves positivity, then for all bounded measurable $E,F\subseteq\mathbb R^n$,

$$
\int_{E\times F}K(x,y)\,dx\,dy=\langle\mathbf 1_E,T\mathbf 1_F\rangle
$$

is real and nonnegative. If $E$ or $F$ is a null set, the integral is $0$.

## Depends on

- [Preserving and improving positivity in $L^2$](../../positivity-and-schr-dinger-ground-states/preserving-and-improving-positivity-in-l2.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for complex $L^2(\mathbb R^n)$.
- [Integrability near every point of a subset](../../../../MeasureTheory/integration/bochner-integration-and-integrability/local-integrability-along-a-set/integrability-near-every-point-of-a-subset.md), for local integrability of $K$.

## Proof depends on

- [Testing positivity by pairings](../../positivity-and-schr-dinger-ground-states/testing-positivity-by-pairings.md), for nonnegativity of $\langle g,Tf\rangle$ for nonzero nonnegative $f,g$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md), for writing an integral over the product as an iterated integral.
- [Outer measure of a Cartesian rectangle](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md), for the product measure of a rectangle, including the null case.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
