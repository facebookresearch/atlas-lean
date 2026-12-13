# Darvasi-Soller confidence interval for QTL location

For a backcross or F2 with a QTL of standardized substitution effect delta, the 95 percent confidence interval for map position is approximately 3000 over k N delta squared centimorgans.

Let a backcross ($k=1$) or F2 ($k=2$) population of $N\ge1$ individuals be genotyped with dense markers, let a single QTL have allele substitution effect $\delta\ne0$ in residual standard deviation units, and let its position be estimated by interval mapping in the regime of the source's simulations (the QTL is detected and the interval is short compared with the chromosome).

**Theorem (Darvasi and Soller, 1997).** Under the hypotheses above the simulation-calibrated approximation to the 95 percent confidence interval for QTL position is

$$
\mathrm{CI}_{95}\approx\frac{3000}{k\,N\,\delta^2}\ \text{cM},
$$

so resolution improves inversely with sample size and squared effect.

## Depends on

None.

## Proof depends on

- [Interval mapping of quantitative trait loci (Lander–Botstein)](../../../quantitative-genetics/informative-trait-selection-for-multitrait-qtl-mapping/lander-botstein-interval-mapping-of-quantitative-trait-loci.md)
- [Haley–Knott regression with additive and dominance effects](../../../quantitative-genetics/covariance-between-relatives/haley-knott-regression-with-additive-and-dominance-effects.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Interval mapping likelihood and location estimation.
2. Asymptotic variance of the location estimator.
3. Closed-form confidence interval.

## Sources

- [A. Darvasi and M. Soller, *A simple method to calculate resolving power and confidence interval of QTL map location*, Behavior Genetics 27 (1997), 125-132](https://doi.org/10.1023/A:1025685324830)
