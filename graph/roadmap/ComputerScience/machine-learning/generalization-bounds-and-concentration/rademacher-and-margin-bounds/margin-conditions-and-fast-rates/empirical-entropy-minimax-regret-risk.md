# Empirical entropy, minimax regret and minimax risk

For square-loss regression over a class whose empirical entropy is at most of order $\varepsilon^{-p}$, the well-specified minimax risk is at most of order $n^{-2/(2+p)}$ for all $p$, while the misspecified regret is at most of order $n^{-2/(2+p)}$ for $p < 2$ and $n^{-1/p}$ for $p > 2$, all up to logarithms.

Let $\mathcal{F}$ be a nonempty class of measurable functions $\mathcal{X} \to [-1,1]$, regular enough that the risks and selections below are measurable (the entropy bound alone does not give this), satisfying the uniform empirical entropy bound

$$
\sup_{n \ge 1}\sup_{x_1, \dots, x_n \in \mathcal{X}}\log N\big(\varepsilon, \mathcal{F}, L_2(\mu_{x_1,\dots,x_n})\big) \le A\,\varepsilon^{-p}, \qquad \varepsilon \in (0,1],
$$

for some $A > 0$ and $p > 0$, where $\mu_{x_1,\dots,x_n}$ is the empirical measure of the design points. Observe $n$ i.i.d. pairs $(X_i, Y_i)$ from a law $P$ on $\mathcal{X} \times [-1,1]$, and measure an estimator $\hat f$ by the excess risk $\mathbb{E}(\hat f(X) - Y)^2 - \inf_{f \in \mathcal{F}}\mathbb{E}(f(X) - Y)^2$, where the outer expectation is over the training sample and an independent test pair $(X, Y) \sim P$.

**Theorem (Rakhlin-Sridharan-Tsybakov).** (i) Well-specified case: over laws with $\mathbb{E}[Y \mid X] \in \mathcal{F}$, there is an estimator whose excess risk is $O(n^{-2/(2+p)})$ up to logarithmic factors, for every $p > 0$. (ii) Misspecified case (arbitrary laws on $\mathcal{X} \times [-1,1]$): there is an estimator, combining empirical risk minimization on a net with aggregation, whose excess risk (regret) is $O(n^{-2/(2+p)})$ for $p < 2$ and $O(n^{-1/p})$ for $p > 2$, up to logarithmic factors (with an extra logarithm at $p = 2$). (iii) These rates are minimax optimal over the classes of laws in (i) and (ii) for suitable classes $\mathcal{F}$ with matching lower entropy.

Least squares over $\mathcal{F}$ itself can be strictly suboptimal in the misspecified case when $p < 2$: for the two constants $\mathcal{F} = \{-1, 1\}$, which satisfy the entropy bound for every $p$, its worst-case excess risk is of order $n^{-1/2}$. For $p > 2$ it attains the rate $n^{-1/p}$ of (ii), by uniform convergence.

## Expansion

Upper bounds use an offset (localized) Rademacher complexity and a two-stage procedure: discretize $\mathcal{F}$ at a scale balancing approximation and estimation, then aggregate the net with an exponential-weights or star-type procedure whose regret is logarithmic in the net size; chaining the remainder gives the two regimes depending on whether the entropy integral converges. Lower bounds embed packings into Fano-type arguments. A good expansion adds pages for offset Rademacher complexity, empirical entropy growth classes and the aggregation step.

## Depends on

- [Empirical Covering Number](../../rademacher-complexity/empirical-covering-number.md)
- [Matching aggregation rates in random-design Gaussian regression](../small-ball-and-aggregation/matching-random-design-aggregation-rates.md)

## Proof depends on

- [Q-aggregation estimator and sharp oracle inequality](../small-ball-and-aggregation/q-aggregation-estimator-and-oracle-inequality.md)
- [Dudley's entropy integral bound for empirical Rademacher complexity](../dudley-entropy-integral-for-rademacher-complexity.md)
- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)

## Sources

- Alexander Rakhlin, Karthik Sridharan, Alexandre B. Tsybakov, *Empirical entropy, minimax regret and minimax risk*, Bernoulli 23(2) (2017), Theorems 1-3 (minimax regret and risk in terms of empirical entropy). <https://doi.org/10.3150/14-bej679>
