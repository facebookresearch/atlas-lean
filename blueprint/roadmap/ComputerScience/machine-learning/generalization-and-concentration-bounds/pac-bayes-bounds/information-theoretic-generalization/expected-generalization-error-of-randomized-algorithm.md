# Expected generalization error of a randomized learning algorithm

Modeling a learning algorithm as a Markov kernel $P_{W \mid S}$ from training samples $S \sim \mu^{\otimes n}$ to hypotheses $W \in \mathcal{W}$ defines its expected generalization error $\operatorname{gen}(\mu, P_{W \mid S}) = \mathbb{E}[L_\mu(W) - L_S(W)]$.

Let $(\mathcal{Z}, \mathcal{F}_\mathcal{Z})$ be an instance space with data distribution $\mu$, let $(\mathcal{W}, \mathcal{F}_\mathcal{W})$ be a hypothesis space, let $n \ge 1$, and let $\ell : \mathcal{W} \times \mathcal{Z} \to \mathbb{R}$ be a measurable loss function.

A **randomized learning algorithm** is a Markov kernel $P_{W \mid S}$ from $\mathcal{Z}^n$ to $\mathcal{W}$. Together with the i.i.d. training sample $S = (Z_1, \dots, Z_n) \sim \mu^{\otimes n}$, this induces a joint probability measure $P_{S, W} = \mu^{\otimes n} \otimes P_{W \mid S}$ on $\mathcal{Z}^n \times \mathcal{W}$, with marginal hypothesis law $P_W$.

Assuming $\ell(W, Z)$ and $\ell(W, Z_i)$ are integrable under $P_W \otimes \mu$ and $P_{S, W}$ respectively, let $L_\mu(w) = \mathbb{E}_{Z \sim \mu}[\ell(w, Z)]$ be the population risk and $L_S(w) = \frac{1}{n} \sum_{i=1}^n \ell(w, Z_i)$ the empirical risk. The **expected generalization error** of $P_{W \mid S}$ under $\mu$ is

$$
\operatorname{gen}(\mu, P_{W \mid S}) = \mathbb{E}_{(S, W) \sim P_{S, W}}\bigl[L_\mu(W) - L_S(W)\bigr].
$$

For an independent ghost copy $(\bar{S}, \bar{W}) \sim \mu^{\otimes n} \otimes P_W$, Fubini's theorem identifies $\mathbb{E}[L_\mu(W)]$ with $\mathbb{E}[L_{\bar{S}}(\bar{W})]$. This joint-distribution framing requires no uniform convergence over $\mathcal{W}$.

## Depends on

- [Expected risk](../../rademacher-and-margin-bounds/risk.md)
- [Empirical risk](../../rademacher-and-margin-bounds/empirical-risk.md)

## Proof depends on

- [Expected risk](../../rademacher-and-margin-bounds/risk.md)
- [Empirical risk](../../rademacher-and-margin-bounds/empirical-risk.md)

## Sources

- A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Section 2. <https://proceedings.neurips.cc/paper/2017/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html>
- D. Russo and J. Zou, *How much does your data exploration overfit? Controlling bias via information usage*, IEEE Transactions on Information Theory 66(1) (2020), 302–323, Section II. <https://doi.org/10.1109/TIT.2019.2945779>
