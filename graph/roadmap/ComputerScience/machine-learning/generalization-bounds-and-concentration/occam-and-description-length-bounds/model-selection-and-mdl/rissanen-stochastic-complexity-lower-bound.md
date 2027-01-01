# Rissanen's lower bound on universal coding redundancy

For a $k$-parameter family whose parameter can be estimated at rate $\sqrt n$ uniformly on compact sets, every code has expected redundancy at least $(k/2 - \epsilon)\log n$ on each compact set of parameters, except on a subset whose Lebesgue measure tends to zero; a matching upper bound needs additional hypotheses.

Let $\{P_\theta : \theta \in \Theta\}$, $\Theta \subseteq \mathbb{R}^k$ open, be a family of distributions of i.i.d. sequences on a finite alphabet, depending measurably on $\theta$, and assume there is an estimator $\hat\theta_n$ such that $\sqrt{n}(\hat\theta_n - \theta)$ is bounded in $P_\theta$-probability uniformly over compact subsets of $\Theta$. For any sequence of probability distributions $Q_n$ on $n$-sequences (that is, ideal code lengths $-\log Q_n$), let $\mathcal{R}_n(\theta) = D(P_\theta^n \,\|\, Q_n)$ be the expected redundancy.

**Theorem (Rissanen).** For every $\epsilon > 0$, every compact $K \subseteq \Theta$ and every sequence $(Q_n)$,

$$
\lim_{n \to \infty} \operatorname{Leb}\big\{\theta \in K : \mathcal{R}_n(\theta) < (k/2 - \epsilon)\log n\big\} = 0 .
$$

This is a statement in Lebesgue measure for each $n$; it does not assert that $\liminf_n \mathcal{R}_n(\theta)/\log n \ge k/2$ for almost every $\theta$, which can fail for codes adapted to moving parameter windows. Under additional regularity (for example the Clarke-Barron conditions), Bayes mixture codes attain $\mathcal{R}_n(\theta) = (k/2)\log n + O(1)$, so the constant $k/2$ is sharp.

## Expansion

Partition $K$ into cubes of side of order $n^{-1/2+\eta}$; by the uniform $\sqrt n$-consistency, laws with parameters in well-separated cubes put most of their mass on disjoint sets of sequences, and a single probability $Q_n$ can assign large probability to the typical sets of only few cubes. Relative entropy lower-bounds then show that all but a vanishing volume fraction of parameters incur redundancy at least $(k/2 - \epsilon)\log n$. A good expansion adds pages for redundancy as relative entropy and the cube-counting argument.

## Depends on

- [Kraft's inequality for prefix codes](../../../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Minimum description length bound](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/minimum-description-length-bound.md)

## Proof depends on

- [Kraft's inequality for prefix codes](../../../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)

## Sources

- Jorma Rissanen, *Stochastic complexity and modeling*, Annals of Statistics 14(3) (1986), Theorem 1 (lower bound on expected redundancy for almost every parameter). <https://doi.org/10.1214/aos/1176350051>
