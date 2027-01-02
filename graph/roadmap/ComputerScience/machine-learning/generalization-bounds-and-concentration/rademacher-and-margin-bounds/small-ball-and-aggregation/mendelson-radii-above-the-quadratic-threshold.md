# Rademacher bound above the quadratic radius

Let $H$ be a nonempty class of real square-integrable measurable functions on a probability space
$(\mathcal X,\mu)$. Suppose $H$ is closed under pointwise multiplication by each scalar $0<\lambda\le 1$.
For $N\ge1$ take independent $X_i$ of law $\mu$ and independent uniform signs $\varepsilon_i$ independent
of the $X_i$. Use the quadratic radius $\beta_N(H,\kappa)$ with $\kappa>0$ and measurable localized suprema.
For every finite $r>\beta_N(H,\kappa)$,

$$
\mathbb E\sup_{\substack{h\in H\\\|h\|_{L^2(\mu)}\le r}}
\left|\frac1N\sum_{i=1}^N\varepsilon_i h(X_i)\right|\le\kappa r.
$$

No estimate at the infimum is required. If the radius is infinite there is no such $r$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Rademacher distribution](../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-distribution.md)
- [Mendelson's quadratic radius](mendelson-quadratic-radius.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md) with the nonnegative extended expectation as in the quadratic radius.
- [Star-hull of a function class and sub-root functions](../localized-rademacher-and-fast-rates/star-hull-and-sub-root-function.md) for radial scaling, here only for positive scalars.

## Proof depends on

None.

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, §5, PDF p. 9, the inequality following Definition 5.1 (positive scaling and strict threshold).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), §5, p. 20, following Definition 5.2.
- G. Lugosi and S. Mendelson, *Risk minimization by median-of-means tournaments*, [arXiv:1608.00757v1](https://arxiv.org/pdf/1608.00757v1) (2016), §5, p. 23, the scaling argument for the expected supremum on a star-shaped class.
- G. Lugosi and S. Mendelson, [*Risk minimization by median-of-means tournaments*](https://doi.org/10.4171/JEMS/937), Journal of the European Mathematical Society 22(3) (2020), pp. 925–965 (not read; unverified).
