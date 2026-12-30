# Wright–Fisher pair coalescence time against its exponential limit

In the neutral haploid [Wright–Fisher model](../../population-genetics/wright-fisher-markov-chain/wright-fisher.md) with $M \ge 2$ gene copies, two distinct copies have distinct parents in each generation with probability
$1 - 1/M$, independently, so their coalescence time $T$ in generations satisfies $\mathbb P(T > k) = (1 - 1/M)^k$ for $k \in \mathbb N$. Then:

- $T/M$ takes values in the lattice $\frac1M \mathbb N$, a Lebesgue-null set of full $T/M$-probability, so its total-variation distance from $\mathrm{Exp}(1)$ is exactly $1$ for every $M$: no rate in total variation exists.
- In Kolmogorov distance, $\sup_{x \ge 0} |\mathbb P(T/M > x) - e^{-x}| \le 1/M$.

The supremum equals $1 - e^{-1/M}$ and is approached, not attained, as $x \uparrow 1/M$
for $M \ge 2$. This quantifies the [convergence of Wright–Fisher coalescence times to exponential laws](tendsto-no-coal-prob-pow-floor.md) for a pair.

Here $\mathbb N$ includes zero and the geometric waiting time $T$ counts generations up to and including the first merger.
The rate-one exponential law $\mathrm{Exp}(1)$ is the holding-time law for two lineages in Kingman's coalescent.
Total variation is the supremum of the absolute difference in probabilities over Borel sets.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../population-genetics/wright-fisher-markov-chain/wright-fisher.md)
- [Probability of no coalescence in one Wright–Fisher generation](no-coal-prob.md)
- [Geometric number of trials](../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [Holding times of Kingman's coalescent](kingman-times.md)
- [Exponential law](../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Distribution function of an exponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [The cdf is continuous exactly at the non-atoms](../../../Probability/distributions/distribution-functions/cumulative-distribution-function/continuous-at-cdf-iff-measure-singleton.md)
- [Countable sets for measures vanishing on singletons](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/countable-null.md)
- [Total variation distance between probability measures is at most one](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-le-one.md)
- [Strict survival probability](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/survival-eq-one-sub-cdf.md)
- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008) (pair coalescence in the Wright–Fisher model). The bounds are derived here and checked numerically for M = 2, …, 200.

## Expansion

The remaining results are the geometric law of the first merger generation for a Wright–Fisher pair,
the total variation distance between a countably supported law and an atomless law on the real line,
and the sharp Kolmogorov distance from a geometric trial count scaled by its success probability to the rate-one exponential law.
