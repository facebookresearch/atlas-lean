# Paintbox sampling from GEM weights gives the Ewens partition

Let $(P_1, P_2, \dots)$ have the GEM($\theta$) distribution, $P_1 = W_1$ and $P_j = W_j\prod_{i<j}(1 - W_i)$ with $W_i$ i.i.d. $\mathrm{Beta}(1, \theta)$, $\theta > 0$; its decreasing rearrangement has the Poisson–Dirichlet distribution PD($\theta$). Given $(P_j)$, let $X_1, \dots, X_n$ be i.i.d. with $P(X_m = j) = P_j$, and let $\Pi_n$ be the partition of $\{1, \dots, n\}$ by equal values. Then $\Pi_n$ has the Ewens($\theta$) law: $P(\Pi_n = \pi) = \frac{\theta^{k}}{\theta(\theta + 1)\cdots(\theta + n - 1)}\prod_{B \in \pi}(|B| - 1)!$ for a partition $\pi$ with $k$ blocks, which is also the law of the Chinese restaurant process with parameter $\theta$ (Berestycki 2009, Definition 1.3 and Theorem 1.5, which identify the paintbox partition of the stick-breaking frequencies with the Chinese restaurant process, and Theorem 1.6 for this partition formula). The allele-count form, that the allele counts of a sample drawn from PD($\theta$) frequencies follow the Ewens sampling formula, is the one-class case $k = 1$ of the mixture representation on [Refined Ewens sampling formula for multiple mutation classes](multi-class-ewens-sampling-formula/refined-ewens-sampling-formula-for-multiple-mutation-classes.md) and is not restated here; this page states the partition-level law for GEM($\theta$) weights and its identification with the Chinese restaurant law. The stick-breaking definition of GEM($\theta$) is separate from this sampling theorem.

## Depends on

- [Stick-breaking weights](../../../../Probability/bayesian-statistics/dirichlet-process/stick-weight.md)
- [The GEM law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md)
- [Decreasing rearrangement of the weights](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/rank-desc.md)
- [The Poisson–Dirichlet law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/pd-measure.md)
- [Tie partition of a sequence of draws](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/tie-partition.md)
- [Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md)
- [Closed-form law of the Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-prob.md)

## Proof depends on

- [Almost-sure nonnegativity and unit sum of the GEM weights](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/ae-has-sum-gem-measure.md)
- [Characterization of a prescribed tie partition by equalities among draws](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/tie-partition-eq-iff.md)
- [Measurability of the tie partition event](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/measurable-set-tie-partition-eq.md)
- [Integral of a countable sum of nonnegative functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Mixed moments of a beta variable and its complement](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-pow-mul-one-sub-pow-beta-measur.md)
- [Beta-function ratio as a quotient of rising factorials](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-add-nat-div-beta.md)
- [Probability of a prescribed set partition under the Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-apply.md)
- [Hoppe's urn law for the block sizes of the Chinese restaurant process](crp-map-block-sizes-eq-hoppe-law.md)
- [Ewens sampling formula](ewens-prob.md)
- [The allelic partition of the Chinese restaurant process follows the Ewens sampling formula](crp-map-block-sizes.md)

## Expansion

1. The GEM($\theta$) law of the PD($\theta$) masses in size-biased order (order of first appearance in an infinite i.i.d. sample from those masses).
2. The conditional probability of $\Pi_n = \pi$ given the weights as a sum of $\prod_{B \in \pi} P_{j_B}^{|B|}$ over pairwise distinct block labels $j_B$.
3. The equality of the GEM($\theta$) mean of this sum with the Chinese restaurant probability of $\pi$.

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009. <https://arxiv.org/abs/0909.3985>
