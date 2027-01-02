# Uniform small-ball count on the unit sphere

Let $H$ be a nonempty class of measurable real functions of unit $L^2(\mu)$ norm for a probability
measure $\mu$. Evaluate the functions themselves on the sample, with measurable suprema and events.
Take $N\ge 1$ independent draws $X_i$ from $\mu$ and independent uniform signs $\varepsilon_i$ independent
of the draws. Fix $\tau>0$ and put $q=\inf_{h\in H}\mu\{x:|h(x)|\ge 2\tau\}$. Suppose $q>0$ and

$$
\mathbb E\sup_{h\in H}\left|\frac1N\sum_{i=1}^N\varepsilon_i h(X_i)\right|\le\frac{\tau q}{16},
$$

where the expectation includes both sources of randomness. Then with probability at least
$1-2\exp(-Nq^2/2)$ over the sample, every $h\in H$ satisfies

$$
\left|\{i\in\{1,\ldots,N\}:|h(X_i)|\ge\tau\}\right|\ge\frac{Nq}{4}.
$$

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Rademacher distribution](../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-distribution.md)
- [Mendelson's small-ball condition](mendelson-small-ball-condition.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md) with the expectation in $[0,\infty]$ and an infinite supremum counted as $+\infty$, not as $0$.

## Proof depends on

- [McDiarmid's inequality, upper tail](../../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md) with change at most $1/N$ per coordinate.
- Giné–Zinn symmetrization in expectation for the bounded cutoff class, with measurable suprema (see [Symmetrization bound](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/integral-uniform-deviation-le-two-mul-ra.md) for the countable case).
- Rademacher contraction for absolute suprema with a $1/\tau$-Lipschitz map vanishing at zero, with factor $2/\tau$ (compare [The contraction lemma](../../rademacher-complexity/rademacher-complexity-coord-map-le.md) for the one-sided convention).

## Expansion

The statement follows the cited Theorem 5.3. Its proof needs two results that the graph states only in narrower forms.

- Giné–Zinn symmetrization in expectation for a bounded class with measurable suprema. The graph states it for countable classes ([Symmetrization bound](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/integral-uniform-deviation-le-two-mul-ra.md)) and, one-sided, for pointwise-separable classes ([Rademacher symmetrization in expectation](../../rademacher-complexity/integral-sup-one-sided-gap-le-two-mul-po.md)). A good expansion adds the measurable-class form, or restricts the statement to a class for which one of these applies.
- Rademacher contraction for absolute suprema: for a $1/\tau$-Lipschitz map vanishing at zero, the expected absolute supremum of the contracted process is at most $2/\tau$ times that of the original. [The contraction lemma](../../rademacher-complexity/rademacher-complexity-coord-map-le.md) states the one-sided form without absolute values and names the absolute form in its sources.

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, Assumption 2.1, PDF p. 4, and Theorem 5.3 with its proof, pp. 10–11 (thresholds, counts, probability and proof inputs).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), Assumption 3.1, p. 13, and Theorem 5.4, pp. 21–22.
