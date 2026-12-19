# Bounds comparing density level error and excess risk

Let $Q,\mu$ be probability measures on a measurable space $X$, with $dQ=h\,d\mu$ for a
measurable $h:X\to[0,\infty)$. Fix $\rho>0$ and put $s=1/(1+\rho)$ and $P=Q\ominus_s\mu$.

If $h$ is bounded, there exists $c>0$ such that every measurable $f:X\to\mathbb R$ satisfies

$$
R_P(f)-R_P^*\le c\,S_{\mu,h,\rho}(f).
$$

If $h$ has $\rho$-exponent $q\in(0,\infty]$, there exists $c'>0$ such that every measurable
$f:X\to\mathbb R$ satisfies

$$
S_{\mu,h,\rho}(f)\le c'\big(R_P(f)-R_P^*\big)^{q/(1+q)},
$$

where the exponent at $q=\infty$ is the limiting value $1$.

## Depends on

- [Symmetric difference error for density level detection](density-level-detection-error.md)
- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Density exponent at a level](density-level-exponent.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Marginal and posterior of the labelled mixture](labelled-mixture-posterior.md)
- [The Bayes threshold recovers the density level set](bayes-threshold-for-density-level-detection.md)
- [Excess risk on the density level disagreement set](density-level-excess-risk-identity.md)
- [Density level and classification noise exponents agree](density-level-and-noise-exponents.md): at $q=\infty$ the posterior margin $|2\eta-1|$ is bounded away from zero almost everywhere for the first marginal.
- [Bernstein class condition for fast excess-risk rates](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bernstein-class-condition.md): the binary margin bound for finite positive exponents.

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Theorem 10 and its proof, p. 218, with (1), p. 215, and Proposition 9, (4), pp. 217–218. For the reverse bound the authors invoke A. B. Tsybakov, *Optimal aggregation of classifiers in statistical learning*, Annals of Statistics 32 (2004), Proposition 1 (not read; unverified).
