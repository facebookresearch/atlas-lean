# Necessity in Schweinsberg's criterion

Let $\Lambda$ be a nonzero finite measure on $[0,1]$ with
$\Lambda(\{1\})=0$. Let $\gamma_b$ be its
[block-count drift](../block-count-drift-of-coalescents/block-drift.md),
which is positive for $b\ge2$. If the
[Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
started from singletons comes down from infinity, then

$$\sum_{b=2}^{\infty}\gamma_b^{-1}<\infty.$$

Equivalently, divergence of that sum implies that the coalescent has
infinitely many blocks at every positive time almost surely.

## Depends on

- [Block-count drift](../block-count-drift-of-coalescents/block-drift.md)
- [The Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Proof depends on

- [The drift is nondecreasing](../block-count-drift-of-coalescents/block-drift-mono.md)
- [Entrance dichotomy and finite expected absorption](entrance-dichotomy-and-finite-expected-absorption.md)
- [Upper bound on the expected absorption time](sufficiency-sum-1-gamma-b-infinity-implies-comin.md)
- [Pitman's integral formula for merger rates](../../coalescents/merger-rate-of-le.md)
- [Nonnegativity of merger rates](../../coalescents/merger-rate-nonneg.md)
- [Total merger rate](../../coalescents/total-merger-rate.md)
- [Positivity of the total merger rate](../site-frequency-spectrum-under-coalescents/total-merger-rate-pos.md)
- [The Λ-coalescent rate matrix on a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Block-counting generator](../../coalescents/block-counting-generator.md)
- [Jump matrix of a rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Law of one step of the chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md)
- [Holding times of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Strong Markov property at jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)
- [Mean of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Convergence criterion for monotone real sequences](../../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Poisson construction of the Λ-coalescent](../../coalescents/poisson-construction-gives-the-lambda-coalescent.md)
- [Poisson random measure with σ-finite intensity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Probability of zero under the Poisson law](../../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/negative-binomial-regression/count-data-models/pmf-poisson-zero.md)

## Expansion

- The absorption-time drift identity: for the restriction to $[n]$, $n\ge2$,
  with absorption time $T_n$ and smallest visited block count $L_n(j)$ at
  least $j$, $\mathbb E T_n=\sum_{j=2}^n\mathbb E[\gamma_{L_n(j)}^{-1}]$.
- The upper-half entrance bound: if $\Lambda$ is supported on $[0,1/2]$
  and $n>2^\ell$ for an integer $\ell\ge1$, the block count of the
  restriction to $[n]$ first enters $\{1,\ldots,2^\ell\}$ above
  $2^{\ell-1}$ with probability at least $1/2$.

## Sources

- J. Schweinsberg, "A necessary and sufficient condition for the Λ-coalescent to come down from infinity", Electronic Communications in Probability 5 (2000), 1--11, <https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/1013/1013-3391-1-PB.pdf>, Lemmas 7--9, equations (13)--(16), pp. 6--7. The earlier finite-expectation step is Proposition 5, not the dyadic argument itself.
