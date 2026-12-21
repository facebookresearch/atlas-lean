# Unbiased reward estimates under uniform exploration

For a contextual bandit draw $(X,r)\sim P$ with $K\ge 1$ arms, choose $A$ uniformly on $[K]$ independently of $(X,r)$. From the observed reward $r_A$ form the estimates $Y_b=K r_A\mathbf 1\{A=b\}$ for $b\in[K]$, where $\mathbf 1$ denotes the indicator.

For every arm $b$, and for every policy $h:\mathcal X\to[K]$, respectively,

$$
\mathbb E[Y_b\mid X]=\mathbb E[r_b\mid X]\quad\text{almost surely},
\qquad \mathbb E[Y_{h(X)}]=R(h).
$$

## Depends on

- [Expected regret in contextual bandits with side information](expected-regret-with-side-information.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Indicator function of a set](../../../../../../Algebra/algebraic-identities/indicator-one.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Almost everywhere](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Independent events and random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md)
- [Loss Est expectation](../../../../../../Probability/moments/exp3-loss-estimator/loss-est-expectation.md)

## Sources

- J. Langford and T. Zhang, [*The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), equation (1) and Lemma 2.1, PDF p. 3.
