# Simulation-based calibration: conditional no-ties and randomized ranks

Let $(\widetilde\theta,Y)$ have the Bayesian joint probability law on
$\Theta\times\mathcal Y$, where the parameter space $\Theta$ and the data
space $\mathcal Y$ are standard Borel. Let $K_y$ be the posterior, a
[regular conditional law](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
of $\widetilde\theta$ given $Y=y$. Fix an integer $L\ge0$.
Conditional on $Y$, draw $\theta_1,\ldots,\theta_L$ independently from
$K_Y$, independently of $\widetilde\theta$ given $Y$.

Fix a measurable score $f:\Theta\to\mathbb R$. Write $\theta_0=\widetilde\theta$
and $S_l=f(\theta_l)$ for $0\le l\le L$.

**Strict rank.** Suppose the posterior pushforward $f_\#K_y$ is atomless
for almost every $y$ under the data marginal. Set

$$R=\#\{1\le l\le L:S_l<S_0\}.$$

For each integer $0\le k\le L$,

$$\mathbb P(R=k\mid Y)=\frac1{L+1}\quad\text{almost surely},\qquad
  \mathbb P(R=k)=\frac1{L+1}.$$

**Randomized rank.** Without the atomlessness assumption, let
$U_0,\ldots,U_L$ be independent uniform random variables on $(0,1)$,
jointly independent of $(Y,\theta_0,\ldots,\theta_L)$. Both equalities
hold with $R$ replaced by the lexicographic rank

$$R_{\mathrm{lex}}=\#\{1\le l\le L:S_l<S_0\text{ or }(S_l=S_0\text{ and }U_l<U_0)\}.$$

Both ranks start at zero and are zero when $L=0$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Regular conditional distribution in kernel form](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Conditional independence of two families of events](../../../../Probability/foundations/conditional-independence/factorization-under-the-conditional-kernel.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Pushforward of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Strict rank count](../../../../Probability/hypothesis-testing/split-conformal-prediction/rank-count.md)
- [Law of a uniform random variable](../../../../Probability/distributions/uniform-laws-relative-to-a-reference-measure/the-law-of-a-uniform-random-variable.md)

## Proof depends on

- [Measurable functions of independent variables are independent](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Joint law of a finite independent family](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Atomless measures have null singletons](../../../../MeasureTheory/measures/atomless-measures/null-singleton-class.md)
- [Uniform strict rank count for an atomless i.i.d. real sample](../../../../Probability/nonparametric-survival/distribution-freeness-of-ranks/measure-rank-count-lt-eq.md)
- [Lebesgue measure of an open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)
- [Atomless i.i.d. scores are almost surely distinct](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sample-rank-law/ae-injective-pi.md)
- [Exchangeability of an i.i.d. real sample](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sample-rank-law/map-comp-perm-pi.md)
- [Invariance under the coordinate-permutation action](../../../../Probability/hypothesis-testing/split-conformal-prediction/smul-invariant-measure-of-map-comp-eq.md)
- [Averaging over an invariant finite group](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/measure-eq-card-div-of-ae-card-filter-sm.md)
- [Integrals of conditional expectations over conditioning events](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Background

- [Bayes' rule for discrete observations](posterior-eq-bayes-posterior.md)

## Scope of the rank laws

**Marginal atomlessness is not sufficient.** Let
$\widetilde\theta\sim\operatorname{Uniform}(0,1)$ and observe
$Y=\widetilde\theta$ without noise. The prior score $f(\theta)=\theta$
is atomless, but $K_Y=\delta_Y$, all exact posterior draws equal the truth,
and the strict rank is always zero for $L\ge1$. Constant $f$ is another
zero-rank example. Also, draws having the correct individual posterior
marginals need not suffice: repeating one continuous posterior draw twice
at $L=2$ yields only ranks zero and two. The independence/exchangeability
hypothesis cannot be replaced by unadjusted correlated MCMC output.

Uniform ranks are necessary under these hypotheses, not a converse test
of conditional correctness. A sampler that ignores $Y$ and returns fresh
independent prior draws gives iid scores jointly with the prior truth
before conditioning on $Y$, hence uniform unconditional ranks when the
prior score is atomless. It is still wrong for informative data, including
the noiseless example. This counterexample concerns a fixed
parameter-only score; richer data-dependent diagnostics are separate.

## Sources

- S. Talts et al., *Validating Bayesian inference algorithms with simulation-based calibration*, <https://arxiv.org/abs/1804.06788>, Section 4.1, Theorem 1 and Appendix B. The strict-rank theorem needs a conditional no-ties qualification; the randomized version and the explicit counterexamples are derived above.
