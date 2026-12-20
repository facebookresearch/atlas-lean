# Existence of a price that avoids indirect discrimination

In the setting of the [discrimination-free insurance price](discrimination-free-insurance-price.md), suppose $X$, $D$ take values in standard Borel spaces and $Y$ is real. Let $P^*(x)$ and $P^*(d)$ be probability measures on the ranges of $X$ and $D$ such that the product $P^*(x) \otimes P^*(d)$ is absolutely continuous with respect to the law of $(X, D)$ under $P$, and such that $\int \mathbb E[|Y| \mid X = x, D = d]\, dP^*(x)\, dP^*(d) < \infty$. Then there is a probability measure $P^*$ under which $(X, D)$ has the law $P^*(x) \otimes P^*(d)$ and $Y$ has, given $(X, D) = (x, d)$, its conditional law under $P$; and under this $P^*$,

$$\mathbb E^*[Y \mid X] = \int_d \mu(X, d)\, dP^*(d) = h^*(X) \qquad P^*\text{-almost surely},$$

so the [discrimination-free price](discrimination-free-insurance-price.md) $h^*(X)$ avoids both direct and indirect discrimination in the sense of [these definitions](prices-that-avoid-direct-and-indirect-discrimination.md).

## Depends on

- [Discrimination-free insurance price](discrimination-free-insurance-price.md): $\mu(x, d)$ and $h^*$.
- [Prices that avoid direct and indirect discrimination](prices-that-avoid-direct-and-indirect-discrimination.md): the two properties.

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md): a kernel $\kappa$ from the range of $(X, D)$ to $\mathbb R$ with $\kappa(x, d)$ the conditional law of $Y$ given $(X, D) = (x, d)$ under $P$, determined up to a null set of the law of $(X, D)$; by the absolute continuity, it is determined up to a $P^*(x) \otimes P^*(d)$-null set, and $\mu(x, d) = \int y\, \kappa(x, d)(dy)$ there.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): under $P^* = (P^*(x) \otimes P^*(d)) \otimes \kappa$, the measure on the product of the covariate ranges and $\mathbb R$ obtained from the product law and the kernel, with $Y$, $X$, $D$ the coordinate maps, $X$ and $D$ are independent because the marginal is a product, $Y$ is integrable by the integrability hypothesis, and integrating $Y\,\mathbf 1_A(X)$ first over $y$ and $d$ and then over $x$ gives $\mathbb E^*[Y \mid X] = \int_d \mu(X, d)\, dP^*(d)$.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 2.4, Proposition 14 and its proof; Section 2.3, Remark 13(d); the integrability hypothesis is the requirement $Y \in L^1(P^*)$ of the source's definitions.
