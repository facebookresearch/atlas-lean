# Mean of the InfoNCE ratio under independent sampling

Let $X,Y_1,\ldots,Y_K$ be mutually independent random variables, where $K\ge 1$, $X$ takes values
in a measurable space $\mathcal X$ and all $Y_j$ have the same law on a measurable space $\mathcal Y$.
For every measurable critic $f:\mathcal X\times\mathcal Y\to\mathbb R$,

$$
\mathbb E\!\left[\frac{\exp f(X,Y_1)}{K^{-1}\sum_{j=1}^K\exp f(X,Y_j)}\right]=1.
$$

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §2.3, p. 5174, equation (9), with the roles of the variables exchanged to match equation (10).
