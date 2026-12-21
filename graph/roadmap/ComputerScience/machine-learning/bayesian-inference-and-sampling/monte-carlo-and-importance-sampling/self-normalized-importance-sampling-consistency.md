# Consistency of self-normalized importance sampling and the range of the effective sample size

Let $\pi,q$ be probability measures on a measurable space, with $\pi\ll q$,
and let $\gamma=Z\pi$, where $0<Z<\infty$. Choose a measurable, finite,
nonnegative version $w$ of $d\gamma/dq$; this is possible because the
derivative is finite $q$-almost everywhere. Let $(X_i)_{i\ge0}$ be measurable,
independent samples with common law $q$. For each fixed measurable
$f:\alpha\to\mathbb R$ integrable under $\pi$, and integer $n\ge1$, set
$S_n=\sum_{i<n}w(X_i)$ and define

$$\widehat\pi_n(f)=
\begin{cases}
\displaystyle\frac{\sum_{i<n}w(X_i)f(X_i)}{S_n},&S_n>0,\\
0,&S_n=0.
\end{cases}$$

Then $\widehat\pi_n(f)\to\int f\,d\pi$ almost surely.
In fact $S_n/n\to Z$, so $S_n>0$ eventually almost surely. The chosen
value on zero-denominator prefixes therefore does not affect consistency.
No second moment of $w$ or boundedness of $f$ is required for this claim.
The almost-sure event may depend on the fixed observable $f$.

For any finite nonnegative weights $w_0,\ldots,w_{n-1}$ with $S=\sum_iw_i>0$,
define $\operatorname{ESS}=S^2/\sum_iw_i^2$. Then $1\le\operatorname{ESS}\le n$.
Equality at $n$ holds exactly when all the weights are equal, necessarily
to a positive value; equality at $1$ holds exactly when one weight is
positive. This is a deterministic finite-weight statement, not an assertion
that ESS is an observable-independent variance reduction factor.

If $q=\pi$, then $w=Z$ $q$-almost everywhere, not necessarily at every point
for an arbitrary derivative version. Almost surely all sampled weights
are $Z$, so for every $n\ge1$ the estimator is the ordinary sample mean,
its expectation is $\int f\,d\pi$, and ESS is $n$. The probability-target
weights $w/Z$ are one; the empirical normalized weights are $1/n$.

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Absolute continuity of one measure with respect to another](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity.md)
- [Radon–Nikodym derivative of a measure](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Importance-sampling estimate](is-estimate.md)
- [Monte Carlo estimate](mc-estimate.md)

## Proof depends on

- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Almost everywhere finiteness of the Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-lt-top.md)
- [Recovering an absolutely continuous measure from its derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/with-density-rn-deriv-eq.md)
- [Uniqueness of densities over a σ-finite measure](../../../../MeasureTheory/integration/bochner-integration-and-integrability/equal-set-integrals-determine-an-integrable-func/with-density-eq-iff-of-sigma-finite.md)
- [A constant density scales a measure](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-const.md)
- [Change of measure for importance weights](integral-weight-mul.md)
- [Integrability against a nonzero finite multiple of a measure](../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-smul-measure.md)
- [Integral against a multiple of a measure](../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integral-smul-measure.md)
- [Constant functions are integrable on a finite measure space](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Two members of an independent family of random variables are independent](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md)
- [Importance sampling is consistent](tendsto-is-estimate.md)
- [Limit of a quotient in a group with zero](../../../../Topology/topological-rings-fields/topological-groups-with-zero-and-open-unit-group/tendsto-div.md)
- [Effective sample size as inverse Simpson diversity of the normalized weights](effective-sample-size-as-inverse-simpson.md)
- [Inverse Simpson index](../../../../Biology/bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/community-diversity-and-dissimilarity-indices/inverse-simpson-index.md)
- [Bounds on inverse Simpson diversity](../../../../Biology/bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/community-diversity-and-dissimilarity-indices/inverse-simpson-bounds.md)
- [The upper equality case](../../../../Biology/bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/community-diversity-and-dissimilarity-indices/inverse-simpson-eq-card-iff.md)
- [The lower equality case](../../../../Biology/bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/community-diversity-and-dissimilarity-indices/inverse-simpson-eq-one-iff.md)
- [Countable conjunction commutes with almost everywhere](../../../../Probability/bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md)
- [The Monte Carlo estimator is unbiased](integral-mc-estimate.md)

## Background

- [Tendsto importance Sampling normalized](tendsto-importance-sampling-normalized.md)
- [Strong law of large numbers from the ergodic theorem](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Sources

- S. Agapiou, O. Papaspiliopoulos, D. Sanz-Alonso and A. M. Stuart,
  *Importance Sampling: Intrinsic Dimension and Computational Cost*,
  [arXiv:1511.06196v3](https://arxiv.org/pdf/1511.06196v3) (2017),
  §2.1, (2.1) for the estimator at positive total weight, and §2.3.2 for
  the ESS formula, bounds and examples attaining the endpoints. This manuscript
  is background only. The zero-total value is a convention of this page.
  The two converses and the first-moment consistency assertion are not attributed
  to the manuscript. Journal edition: [*Statistical Science* 32(3) (2017), 405–431](https://doi.org/10.1214/17-STS611) (not read; unverified).
- ATLAS, [particle means](https://github.com/facebookresearch/atlas-lean/blob/6d98c84f17f62e9f402040ac96fee5ca17961253/library/Domains/Biology/Phylogenetics/OnlinePhylogeneticSMC.lean#L132-L137)
  for the quotient with value zero at zero total, and [effective sample size](https://github.com/facebookresearch/atlas-lean/blob/6d98c84f17f62e9f402040ac96fee5ca17961253/library/Domains/Biology/Phylogenetics/OnlinePhylogeneticSMC.lean#L47-L81)
  for the raw-weight formula, its identification with inverse Simpson diversity
  and its bounds. The two inverse Simpson equality criteria above concern the
  normalized vector $(w_i/S)_{i<n}$.
- ATLAS, [ordinary importance sampling](https://github.com/facebookresearch/atlas-lean/blob/6d98c84f17f62e9f402040ac96fee5ca17961253/library/CSLibExt/MachineLearning/Sampling/MonteCarlo.lean#L195-L203)
  for the two separate averages with observables $f$ and $1$, and
  [Monte Carlo unbiasedness](https://github.com/facebookresearch/atlas-lean/blob/6d98c84f17f62e9f402040ac96fee5ca17961253/library/CSLibExt/MachineLearning/Sampling/MonteCarlo.lean#L64-L83)
  for the sample mean when $q=\pi$. Neither result asserts the full ratio theorem.
- The main result is derived here: the almost-sure consistency under a first
  moment, the two ESS equality criteria and the case $q=\pi$ are combined from the
  results above, and the proof is in the pull request that added this page. The
  sources above are credited only for the definitions, conventions and ingredients
  named with them.
