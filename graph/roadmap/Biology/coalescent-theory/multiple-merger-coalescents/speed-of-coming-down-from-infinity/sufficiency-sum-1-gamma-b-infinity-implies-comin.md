# The expected absorption time is bounded by the sum of inverse block-count drifts

Let $\Lambda$ be a nonzero finite measure on $[0,1]$ with
$\Lambda(\{1\})=0$. For $b\ge2$, write
$\lambda_b=\sum_{k=2}^b\binom bk\lambda_{b,k}>0$ for the total merger rate
and $\gamma_b=\sum_{k=2}^b(k-1)\binom bk\lambda_{b,k}>0$ for the
[block-count drift](../block-count-drift-of-coalescents/block-drift.md).
Start the [Λ-coalescent](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
from singletons, and let $T_n$ be the absorption time of its restriction to
$[n]$. Then, including $n=1$ with an empty sum,

$$\mathbb E T_n\le\sum_{b=2}^n\gamma_b^{-1}.$$

Therefore $\sum_{b=2}^\infty\gamma_b^{-1}<\infty$ implies
$\mathbb E T_\infty<\infty$ for $T_\infty=\sup_nT_n$, and the coalescent
comes down from infinity by the [entrance and absorption dichotomy](entrance-dichotomy-and-finite-expected-absorption.md).
For unit-rate [Kingman's coalescent](../block-count-drift-of-coalescents/block-drift-dirac-zero.md),
$\gamma_b=\binom b2$ and every decrement is one, giving equality
$\mathbb E T_n=2(1-1/n)$ for $n\ge1$.

## Depends on

- [Pitman's merger rate](../../coalescents/merger-rate.md)
- [Total merger rate of a Λ-coalescent](../../coalescents/total-merger-rate.md)
- [Block-count drift](../block-count-drift-of-coalescents/block-drift.md)
- [The Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

- [Nonnegativity of Λ-coalescent merger rates](../../coalescents/merger-rate-nonneg.md)
- [Positivity of the total merger rate](../site-frequency-spectrum-under-coalescents/total-merger-rate-pos.md)
- [Rate matrix of the finite Λ-coalescent](../../coalescents/rate-matrix.md)
- [Input law of the finite Λ-coalescent](../../coalescents/input-measure.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Independence of early and late steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-indep.md)
- [Holding times of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Mean of an exponentially distributed random variable](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-eq-inv-of-exp-measure.md)
- [Jump matrix of a rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [The jump chain seen through the number of blocks](../site-frequency-spectrum-under-coalescents/jump-step-comp-length.md)
- [The drift is nondecreasing](../block-count-drift-of-coalescents/block-drift-mono.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Entrance dichotomy and finite expected absorption](entrance-dichotomy-and-finite-expected-absorption.md)
- [Kingman's block-count drift](../block-count-drift-of-coalescents/block-drift-dirac-zero.md)
- [Sum of reciprocals of binomial coefficients $\binom{k}{2}$](../../kingman-s-coalescent-and-watterson-s-estimator/sum-inv-choose-two.md)

## Expansion

The absorption-time drift identity for the restriction to $[n]$: let $r$
be the number of mergers up to absorption, $N_0=n$ and $N_i$ the block
count after merger $i$ for $1\le i\le r$. Then

$$\mathbb E T_n=\mathbb E\sum_{i=1}^r\frac{N_{i-1}-N_i}{\gamma_{N_{i-1}}}.$$

## Sources

- J. Schweinsberg, "A necessary and sufficient condition for the Λ-coalescent to come down from infinity", Electronic Communications in Probability 5 (2000), 1--11, <https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/1013/1013-3391-1-PB.pdf>, Lemma 6 and equation (12), p. 5.
- N. Berestycki, *Recent progress in coalescent theory* (2009), <https://arxiv.org/abs/0909.3985>, Section 3.1.5, equations (72)--(73).
