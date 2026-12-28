# The entrance dichotomy and finite expected absorption of a Λ-coalescent

Let $\Lambda$ be a nonzero finite measure on $[0,1]$ with
$\Lambda(\{1\})=0$. Start the [Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
from singletons. Write $N(t)$ for its number of blocks, $T_n$ for the
absorption time of its restriction to $[n]$, and
$T_\infty=\sup_n T_n$, allowing the value infinity.
Exactly one of the following occurs:

- almost surely $N(t)<\infty$ for every $t>0$, and $\mathbb E T_\infty<\infty$;
- almost surely $N(t)=\infty$ for every $t>0$, and $T_\infty=\infty$.

Thus coming down from infinity is equivalent to finite expected absorption
time under the stated no-atom-at-one hypothesis. It is not merely a claim
about the eventual merger of each fixed finite sample.

## Depends on

- [The Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Proof depends on

- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Consistency of finite Λ-coalescent path laws under restriction](../../coalescents/path-laws-of-the-coalescent-on-a-finite-sample-a.md)
- [Poisson construction of the Λ-coalescent without an atom at zero](../../coalescents/poisson-construction-gives-the-lambda-coalescent.md)
- [Kingman's binary merger rates](../../coalescents/merger-rate-dirac-zero.md)
- [Pair merger rate of a Λ-coalescent](../../coalescents/merger-rate-two-two.md)
- [Positivity of the total merger rate](../site-frequency-spectrum-under-coalescents/total-merger-rate-pos.md)
- [The star coalescent merges at total rate one](../site-frequency-spectrum-under-coalescents/total-merger-rate-dirac-one.md)
- [Holding times of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [The standard exponential clock of the chain's step law](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure-map-snd.md)
- [Mean of an exponentially distributed random variable](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-eq-inv-of-exp-measure.md)
- [Strong Markov property of a compact Feller realization](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/strong-markov-property-of-a-compact-feller-realization.md)
- [Kolmogorov's zero–one law for independent σ-algebras](../../../../Probability/foundations/independence-and-zero-one-laws/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dominated convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [The Paley–Zygmund inequality](../../../../Probability/concentration-inequalities/paley-zygmund.md)

## Sources

- J. Pitman, *Coalescents with multiple collisions*, Technical Report 495, revised March 23, 1999, <https://statistics.berkeley.edu/sites/default/files/tech-reports/495.pdf>, Theorem 1, Corollary 3 and Proposition 23 (pp. 3--4, 21--22). The binary-clock supplement realizes an atom at zero.
- J. Schweinsberg, "A necessary and sufficient condition for the Λ-coalescent to come down from infinity", Electronic Communications in Probability 5 (2000), 1--11, <https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/1013/1013-3391-1-PB.pdf>, Proposition 5 and equation (11), pp. 4--5. The second-moment bound is written out above; divergence of unconditional event probabilities alone is not used as a conditional Borel--Cantelli hypothesis.
