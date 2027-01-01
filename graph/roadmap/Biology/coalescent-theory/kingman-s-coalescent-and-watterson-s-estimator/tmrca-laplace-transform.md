# Laplace transform of the time to the most recent common ancestor in Kingman's coalescent

In Kingman's coalescent with $n \ge 2$ lineages the holding times $T_k \sim \mathrm{Exp}\bigl(\binom k2\bigr)$, $2 \le k \le n$, are independent (Tavaré 2004, Sec. 2.3), so the [time to the most recent common ancestor](tmrca.md) $T_{\mathrm{MRCA},n} = \sum_{k=2}^n T_k$ has

$$E\bigl[e^{-sT_{\mathrm{MRCA},n}}\bigr] = \prod_{k=2}^n \frac{\binom k2}{\binom k2 + s}, \qquad s > -1,$$

and $E[e^{-sT_{\mathrm{MRCA},n}}] = \infty$ for $s \le -1$, since the smallest rate is $\binom22 = 1$. For every $s > -1$, as $n \to \infty$ these transforms converge to the convergent infinite product $\prod_{k \ge 2}\binom k2/(\binom k2 + s)$ (convergent because $\sum_k s/\binom k2$ converges), which is the Laplace transform of the [time to the most recent common ancestor of the whole population](time-to-the-most-recent-common-ancestor-of-the-w.md) $T_\infty = \sum_{k \ge 2}T_k$, with all $T_k$ on one probability space as there: by that page $T_{\mathrm{MRCA},n} \uparrow T_\infty$ almost surely, so for $s \ge 0$ the variables $e^{-sT_{\mathrm{MRCA},n}}$ are bounded by $1$ and converge to $e^{-sT_\infty}$ (bounded convergence), and for $-1 < s < 0$ they increase to $e^{-sT_\infty}$ (monotone convergence).

## Depends on

- [Holding times of Kingman's coalescent](kingman-times.md)
- [Time to the most recent common ancestor](tmrca.md)
- [Time to the most recent common ancestor of the whole population under Kingman’s coalescent](time-to-the-most-recent-common-ancestor-of-the-w.md)

## Proof depends on

- [Moment generating function of the gamma distribution](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-mgf/mgf-gamma-measure-of-lt.md), for the exponential law, which has shape $1$
- [The integral of a product of independent functions](../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Related topics

- [Closed form of the Laplace transform of the coalescent time of the whole population](closed-form-laplace-transform-of-the-population-tmrca.md)

## Sources

- Original result: J. F. C. Kingman, The coalescent, Stochastic Process. Appl. 13 (1982), 235–248. <https://doi.org/10.1016/0304-4149(82)90011-4> The holding times follow Tavaré (2004), Sec. 2.3.
- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188.
