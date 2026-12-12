# CDF bounds for the sampled iterate

Consider a sample path of [categorical policy evaluation](../categorical-evaluation-with-mixture-updates.md) with its mixture step sizes in $[0,1]$. Let $\eta_t(q)$ be the return law at state–action pair $q$ and time $t$. Fix $k,s\geq0$ and suppose that at every time $t\geq s$ the [endpoint bounds](../monotone-averaged-projected-iterates.md) satisfy $L_k\preceq\eta_t\preceq U_k$, in first-order stochastic dominance at every pair. Start the two [comparison laws](comparison-law.md) $H^{U_k}$ and $H^{L_k}$ and the [accumulated noise](accumulated-noise.md) $W$ at this same $s$.

For every $t\geq s$, every $q$ and every real $y$, write $I_y=(-\infty,y]$ and $F_\nu(y)=\nu(I_y)$ for the cumulative distribution function of a probability law $\nu$. Then

$$
F_{H^{U_k}_t(q)}(y)+W_t(q)(I_y)\ \leq\ F_{\eta_t(q)}(y)\ \leq\ F_{H^{L_k}_t(q)}(y)+W_t(q)(I_y).
$$

## Depends on

- [Categorical mixture update](../categorical-evaluation-with-mixture-updates.md)
- [Averaged endpoint bounds](../monotone-averaged-projected-iterates.md)
- [First-order stochastic domination](../../../../../../Probability/correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md)
- [CDF of a return law](../../cdf.md)
- [Comparison law](comparison-law.md)
- [Accumulated sampling noise](accumulated-noise.md)

## Proof depends on

- [Monotonicity of the projected categorical Bellman operator](../categorical-operators-are-monotone.md)

## Sources

- M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, [supplement](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf), §9.3, the comparison following equation (14) in the proof of Lemma 6, with the lower comparison by symmetry; [main paper](https://proceedings.mlr.press/v84/rowland18a/rowland18a.pdf), §4.3, Proposition 5.
