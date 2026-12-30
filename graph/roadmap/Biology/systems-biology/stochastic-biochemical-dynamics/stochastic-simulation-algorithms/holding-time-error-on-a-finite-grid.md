# Holding-time error on a finite grid

At a state of the direct method with $R \ge 1$ reactions, let $a_i \ge 0$ be the
propensities and $a_0 = \sum_{i=1}^R a_i > 0$. Suppose the computed values satisfy
$|\hat a_i-a_i| \le \eta a_i$ for every $i$, where $0 \le \eta < 1$, and write
$\hat a_0 = \sum_{i=1}^R \hat a_i$. Take $M = 2^b$ with integer $b \ge 0$.

For $U$ uniform on $(0,1)$, set $V = \lceil MU\rceil/M$. Then $V$ is uniform on
$\{k/M : k=1,\ldots,M\}$. The grid excludes zero, where the logarithm is undefined.
With exact arithmetic on these inputs, the two holding times are

$$
\tau = -\frac{\log U}{a_0}, \qquad
\hat\tau = -\frac{\log V}{\hat a_0}.
$$

The law of $\tau$ is exponential with rate $a_0$. Every discrete holding-time law,
including that of $\hat\tau$, has total-variation distance $1$ from this law,
where the distance is the supremum of the absolute probability difference over
Borel sets. Under the coupling above, for every $0 < \delta < 1$,

$$
\Pr\left(
 |\hat\tau-\tau| >
 \frac{\log(1+1/(M\delta))+\eta\log(1/\delta)}{(1-\eta)a_0}
\right) \le \delta.
$$

## Depends on

- [Gillespie direct method (stochastic simulation algorithm)](../gillespie-direct-method.md)
- [Positive-endpoint grid](grid-point.md)
- [Exponential probability law with positive rate](../../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Positivity of the computed total propensity](sum-pos-of-rel-le.md)
- [Distribution function of an exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Total variation distance at most one for probability measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-le-one.md)

## Expansion

- Total-variation distance between a discrete law and an atomless law on the real line.
- A tail bound for the error in the logarithm of a uniform draw rounded up to the grid.

## Sources

- The [direct method](../gillespie-direct-method.md) supplies the ideal holding-time convention. The error bounds are derived here.
