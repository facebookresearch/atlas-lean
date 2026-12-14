# Expected generalization error of a randomized learning algorithm

Modeling a learning algorithm as a Markov kernel $P_{W \mid S}$ from training samples $S \sim \mu^{\otimes n}$ to hypotheses $W \in \mathcal{W}$ defines its expected generalization error $\operatorname{gen}(\mu, P_{W \mid S}) = \mathbb{E}[L_\mu(W) - L_S(W)]$.

Let $(\mathcal{Z}, \mathcal{F}_\mathcal{Z})$ be an instance space with data distribution $\mu$, let $(\mathcal{W}, \mathcal{F}_\mathcal{W})$ be a hypothesis space, let $n \ge 1$, and let $\ell : \mathcal{W} \times \mathcal{Z} \to \mathbb{R}$ be a real loss function.

A **randomized learning algorithm** is a Markov kernel $P_{W \mid S}$ from $\mathcal{Z}^n$ to $\mathcal{W}$. Together with the i.i.d. training sample $S = (Z_1, \dots, Z_n) \sim \mu^{\otimes n}$, this induces a joint probability measure $P_{S, W} = \mu^{\otimes n} \otimes P_{W \mid S}$ on $\mathcal{Z}^n \times \mathcal{W}$, with marginal hypothesis law $P_W$.

Let $L_\mu(w) = \mathbb{E}_{Z \sim \mu}[\ell(w, Z)]$ be the [population risk](../../risk.md) and $L_S(w) = \frac{1}{n} \sum_{i=1}^n \ell(w, Z_i)$ the [empirical risk](../../empirical-risk.md). The **expected generalization error** of $P_{W \mid S}$ under $\mu$ is

$$
\operatorname{gen}(\mu, P_{W \mid S}) = \mathbb{E}_{(S, W) \sim P_{S, W}}\bigl[L_\mu(W) - L_S(W)\bigr].
$$

When $L_\mu(W) - L_S(W)$ is not integrable under $P_{S, W}$, the value is set to $0$.

## Sources

- A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Section 1, Eq. (4) (p. 2), stated there for a nonnegative loss, and Sections 3.1–3.2. <https://proceedings.neurips.cc/paper/2017/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html>
- D. Russo and J. Zou, *How much does your data exploration overfit? Controlling bias via information usage*, IEEE Transactions on Information Theory 66(1) (2020), 302–323, Section II. <https://doi.org/10.1109/TIT.2019.2945779>
