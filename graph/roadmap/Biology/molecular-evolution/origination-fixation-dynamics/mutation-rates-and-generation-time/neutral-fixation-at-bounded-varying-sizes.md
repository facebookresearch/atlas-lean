# Neutral fixation at bounded, varying population sizes

On a probability space with law $\mathbb P$, fix a starting generation
$t\in\mathbb N$ and a positive integer $B$. For each integer $v\ge t$,
let the number $M_v$ of copies in generation $v$ be a deterministic
integer between $1$ and $B$. Mark a fixed set of $i$ copies
at time $t$, where $0\le i\le M_t$. Given the history $\mathcal F_v$ of
parent choices through generation $v$, the $M_{v+1}$ offspring choose
parents independently and uniformly from the $M_v$ copies. Each offspring
inherits its parent's mark or lack of a mark.

Let $X_v$ be the fraction of marked copies in generation $v$ and put

$$\tau=\inf\{k\in\mathbb N:X_{t+k}\in\{0,1\}\},$$

where $0\in\mathbb N$ and $\inf\varnothing=\infty$. For every integer
$k\ge 0$ the absorption delay satisfies

$$\mathbb P(\tau>k)\le (1-B^{-B})^k.$$

Absorption occurs in finite time almost surely, and the probability of
fixation of the mark is

$$\mathbb P(\exists k\in\mathbb N:\ X_{t+k}=1)=\frac{i}{M_t}.$$

For $i=0$ or $i=M_t$ the delay is zero. The bound uses $0^0=1$ when
$B=1$ and $k=0$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Conditional distribution given the history](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independent parent choices under that distribution](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite set of copies](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [One generation of neutral haploid sampling](one-generation-of-neutral-haploid-sampling.md), applied to the conditional law of each generation given the history
- [Probability of sampling from the marked set](../../../../Probability/distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)
- [Independence of functions of the parent choices](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Binomial law of a sum of independent Bernoulli variables with the same parameter](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Mean of the binomial law](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/lintegral-nat-cast-binomial.md)
- [Conditional expectation of a function of a finite count](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/cond-exp-comp-eq-sum.md)
- [Definition of a discrete-time martingale](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Integrating a conditional expectation on a past event](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Geometric upper bound from successive inequalities](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/le-geom.md)
- [Convergence of powers to zero](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md)
- [Convergence in probability by error thresholds](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)
- [Bounded convergence of expectations](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)

## Expansion

The one-generation statements, the binomial law of the marked count, the mean of the frequency and the lower bound $B^{-B}$ on the probability that every offspring chooses a specified parent, have [a page of their own](one-generation-of-neutral-haploid-sampling.md). No further steps need pages.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (December 2019), [§VI.4, pp. 256–257, (VI-9)](https://felsenst.github.io/pgbook/pgbook.pdf#page=274) for haploid sampling and [§VI.7, p. 269](https://felsenst.github.io/pgbook/pgbook.pdf#page=287) for the convention of prescribing successive population sizes in the diploid model. The absorption bound and fixation probability for bounded, varying haploid sizes are derived here.
