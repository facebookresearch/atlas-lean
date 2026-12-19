# Information ratio bound under full information

In the Bayesian regret setting with finite action set $\mathcal A$ and reward range of width at most one, suppose that for each round $t\ge 1$ there is a random variable $Z_t$ taking values in a measurable space $\mathcal Z$ such that $Y_{t,a}=(a,Z_t)$ for every $a\in\mathcal A$. For each fixed $a$, the map $i_a:\mathcal Z\to\mathcal Y$ sending $z$ to $(a,z)$ is measurable, and a measurable map $s_a:\mathcal Y\to\mathcal Z$ recovers the common signal: $s_a(Y_{t,a})=Z_t$ for every $t$.

For Thompson sampling, let $\Delta_t$ and $g_t$ be the expected one-round regret and information gain about the optimal action under the posterior before round $t$. Then for each $t\ge 1$, almost surely

$$
\Delta_t^2\le \tfrac12 g_t,
$$

that is, the information ratio is at most $1/2$.

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Information ratio of Thompson sampling](thompson-sampling-information-ratio.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Posterior identities for Thompson sampling regret and information gain](thompson-sampling-posterior-identities.md)
- [Pinsker's inequality for probability measures](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)
- [Expectations of bounded test functions differ by at most twice the total variation](../../../../../Probability/convergence-of-measures/integral-sub-integral-le-two-mul-total-v.md): applied to a centred and rescaled reward in the bounded-mean comparison.
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md): applied in both directions via $i_a$ and $s_a$ in step (d) of Proposition 4.
- [Finite Jensen inequality for concave functions](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §6.1, Proposition 2, pp. 14-15; §6.2, Fact 9, p. 15 and Appendix A.1, pp. 20-21; §6.4, Proposition 4 and proof, p. 17.
