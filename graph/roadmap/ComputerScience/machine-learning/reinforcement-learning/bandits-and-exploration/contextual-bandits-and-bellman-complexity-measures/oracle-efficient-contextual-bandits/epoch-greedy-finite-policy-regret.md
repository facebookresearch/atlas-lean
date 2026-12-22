# Epoch-greedy regret for a finite policy class

There are universal constants $c,c'>0$ with the following property. For a contextual bandit with $K\ge 1$ arms and a finite policy class $H$ of size $m\ge 2$, the one-step exploitation cost satisfies

$$
\mu_\ell(H,1)\le c^{-1}\sqrt{\frac{K\ln m}{\ell}}
\qquad(\ell=1,2,\ldots).
$$

Run epoch-greedy $B$ with the deterministic counts

$$
s_\ell=\left\lfloor c\sqrt{\frac{\ell}{K\ln m}}\right\rfloor.
$$

Then $\mu_\ell(H,s)\le 1$ for every epoch. For every positive integer horizon $T$, the choice $L=\lfloor c' T^{2/3}(K\ln m)^{1/3}\rfloor$ satisfies

$$
T\le L+\sum_{\ell=1}^L s_\ell,\qquad
\Delta R(B,H,T)\le 2L\le 2c'T^{2/3}(K\ln m)^{1/3}.
$$

## Expansion

- Separate the uniform deviation estimate for the importance-weighted rewards over $H$ and its use in bounding the expected reward gap of the empirical maximizer.
- Give the epoch count for the rounded schedule, counting the exploration round even when $s_\ell=0$.

## Depends on

- [Expected regret in contextual bandits with side information](expected-regret-with-side-information.md)
- [The epoch-greedy algorithm](epoch-greedy-algorithm.md)
- [Exploitation cost of an epoch](epoch-greedy-exploitation-cost.md)

## Proof depends on

- [Unbiased reward estimates under uniform exploration](unbiased-reward-under-uniform-exploration.md)
- [Bernstein's inequality](../../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)
- [Countable subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Epoch-greedy regret with sample-dependent exploitation counts](epoch-greedy-regret-by-epochs.md)
- [Epoch-greedy regret with deterministic exploitation counts](epoch-greedy-deterministic-counts.md)

## Sources

- J. Langford and T. Zhang, [*The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Section 4.1, PDF p. 6, with the coverage condition of Theorem 3.1 and the deterministic bound of Corollary 3.1, PDF p. 5.
