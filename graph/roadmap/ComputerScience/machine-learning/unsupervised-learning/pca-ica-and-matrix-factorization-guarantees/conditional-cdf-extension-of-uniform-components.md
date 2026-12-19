# Extending independent uniform components by one conditional CDF

Let $m\ge 1$. Suppose $Y=(Y_1,\ldots,Y_m)$ has independent coordinates uniform on $[0,1]$, and $Z$ is a real random variable such that $(Y,Z)$ has a joint Lebesgue density. Let $K$ be a regular conditional distribution of $Z$ given $Y$. Set

$$
W=K(Y,(-\infty,Z]).
$$

Then $W$ is uniform on $[0,1]$ and independent of the whole vector $Y$. Thus $(Y,W)$ has the uniform law on $[0,1]^{m+1}$.

Here the conditioning is on the vector $Y$ itself. The [Darmois transform](darmois-conditional-cdf-transform.md) instead conditions each new coordinate on the earlier inputs $X_{<k}$, not on the earlier outputs.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Lebesgue measure on the unit interval](../../../../MeasureTheory/lp-spaces/reverse-h-lder-inequality/icc01.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Properties of the distribution function of a random variable](../../../../Probability/distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)

## Proof depends on

- [Ae mem good Set](../../../../Probability/distributions/distribution-functions/probability-density-functions/ae-mem-good-set.md)
- [Cond Distrib ae eq with Density cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/cond-distrib-ae-eq-with-density-cond-den.md)
- [Measure singleton and continuous cdf](../../../../Probability/distributions/distribution-functions/probability-density-functions/measure-singleton-and-continuous-cdf.md)
- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/cond-density.md)
- [Lintegral comp eq lintegral cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/lintegral-comp-eq-lintegral-cond-density.md) for the conditional-transfer step: the joint law of the conditioning vector and the new coordinate is computed by integrating over the conditional density.
- [Partial integrals of jointly measurable functions against an s-finite measure are measurable](../../../../Biology/epidemiology/stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/measurable-lintegral-of-uncurry.md) for joint measurability of the conditional distribution function at the random threshold, for the density version of the kernel.

## Sources

- A. Hyvärinen and P. Pajunen, [*Nonlinear Independent Component Analysis: Existence and Uniqueness Results*](https://www.cs.helsinki.fi/u/ahyvarin/papers/NN99.pdf), revised submission to *Neural Networks*, 21 September 1998, §2.1, (2)–(3) and Theorem 1, pp. 5–6, for the extension step with a nonempty prefix; the paragraph after (2) treats the ordinary CDF for $m=0$.
- A. E. Brockwell, [*Universal Residuals: A Multivariate Transformation*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2211730/), accepted author manuscript of the paper in *Statistics & Probability Letters* 77(14) (2007), proof of Theorem 1 after (12), for the conditional uniform law in the continuous case.
