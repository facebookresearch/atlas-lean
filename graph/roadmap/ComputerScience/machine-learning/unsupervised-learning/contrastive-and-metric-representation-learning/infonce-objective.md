# InfoNCE objective

Let $P$ be a probability law on the product of measurable spaces $\mathcal X$ and $\mathcal Y$.
Take $K\ge 1$ independent pairs $(X_i,Y_i)$, each with law $P$. A critic is a measurable function
$f:\mathcal X\times\mathcal Y\to\mathbb R$. For each $i$, compare the score of the matched pair
with the scores obtained by keeping $X_i$ fixed and using all $K$ candidates, including $Y_i$:

$$
R_i=\frac{\exp f(X_i,Y_i)}{K^{-1}\sum_{j=1}^K\exp f(X_i,Y_j)}.
$$

When the log ratios are integrable, the **InfoNCE objective** in nats is

$$
I_{\mathrm{NCE},K}(P,f)=\mathbb E\!\left[\frac{1}{K}\sum_{i=1}^K\log R_i\right],
$$

where the logarithm is natural and the expectation is over the whole batch of pairs.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §2.3, p. 5174, equation (10) and the sampling law immediately below it.
- A. van den Oord, Y. Li and O. Vinyals, [*Representation Learning with Contrastive Predictive Coding*](https://arxiv.org/pdf/1807.03748v2), arXiv:1807.03748v2 (2019), §2.3, pp. 3–4, equation (4). Credit for the original InfoNCE loss only; this is an unrefereed preprint.
