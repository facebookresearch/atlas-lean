# Random reactive strategies when one player revises

For reactive strategies $s_1 = (p_1, q_1)$ and $s_2 = (p_2, q_2)$, taken as points of $\mathbb{R}^2$, put $\varrho_i = p_i - q_i$ and let

$$C(s_1, s_2) = \frac{q_1 + \varrho_1 q_2}{1 - \varrho_1\varrho_2}$$

be the [cooperation rate](cooperation-rate.md) of $s_1$ against $s_2$, with value $0$ where the denominator vanishes. Let $\lambda$ be the [uniform law](uniform-reactive-strategy.md) on the unit square of reactive strategies. For two independent strategies with law $\lambda$, $|\varrho_1\varrho_2| < 1$ holds almost surely, and then $C(s_1, s_2)$ is the [long-run cooperation probability](tendsto-cooperation-rate.md) from every initial law of the outcomes.

1. The function $C$ is integrable for $\lambda \otimes \lambda$, and its mean is $1/2$.
2. Let $N \ge 2$ players update by [pairwise comparison](pairwise-comparison-step.md) with mutation probability $u = 1$: one player, chosen uniformly, takes a new strategy with law $\lambda$. Then the law $\lambda^{\otimes N}$, under which the $N$ strategies are independent and uniform, is stationary. The imitation laws, one probability measure for each player and each vector of current strategies, play no role, and nothing is assumed about how they depend on that vector. Under $\lambda^{\otimes N}$ the [mean cooperation over ordered pairs of distinct players](population-cooperation-2.md) is integrable, and its mean is $1/2$.

[Random reactive strategies cooperate half the time](random-reactive-strategies-cooperate-half-the-time.md) covers both update schemes, one player or all players revising. [Average of a pairwise function over ordered pairs of distinct players](../population-cooperation.md) explains the average for any function of two strategies.

## Sources

- J. Tkadlec, C. Hilbe, M. A. Nowak, "Mutation enhances cooperation in direct reciprocity", Proceedings of the National Academy of Sciences of the USA (2023), <https://doi.org/10.1073/pnas.2221080120> (PMC10193978): main text, Results, *Model Framework*, and Materials and Methods, *Case u = 1 (No Selection)*; SI Appendix, Supplementary Note 2, Theorem 1 and Lemma 2. The integrability and the arbitrary imitation laws are added here.
