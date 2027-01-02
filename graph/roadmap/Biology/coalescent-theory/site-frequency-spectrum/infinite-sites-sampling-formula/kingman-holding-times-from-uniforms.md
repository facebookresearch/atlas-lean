# Kingman holding times from independent uniforms

Let $n \ge 2$ be an integer and let $U_n,\ldots,U_2$ be independent random variables, each uniform on $(0,1)$. For $j=n,\ldots,2$, set

$$
T_j = \frac{-2\log U_j}{j(j-1)}.
$$

Then $(T_n,\ldots,T_2)$ are [Kingman holding times](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md) for a sample of size $n$: they are mutually independent and $T_j$ has the exponential law with rate $\binom{j}{2}$. Here time is scaled so that each unordered pair of lineages merges at rate one.

## Depends on

- [Holding times of Kingman's coalescent](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)

## Proof depends on

- [Positivity of the number of pairs](../../kingman-s-coalescent-and-watterson-s-estimator/choose-two-pos.md)
- [Inverse distribution function of the exponential law](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/is-cdf-bijection-exp-measure.md)
- [Sampling by an inverse distribution function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/has-law-comp.md)
- [Measurable functions of independent random variables are independent](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, 2008, §1.2.1, pp. 8–10, Theorem 1.4 (time units) and “Simulating the coalescent,” algorithm below Fig. 1.6 and the following uniform sampling formula ([author's final version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf)).
