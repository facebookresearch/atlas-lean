# The superhedging price of indicators is an outer measure

For the [superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md), $\bar P(\emptyset) = 0$, $\bar P(A) \le \bar P(B)$ whenever $A \subseteq B$, and $\bar P(\bigcup_n A_n) \le \sum_n \bar P(A_n)$ for every sequence of subsets $A_n \subseteq \Omega$.

## Depends on

- [Superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md)

## Proof

The first two properties follow from the definition. For subadditivity we may assume $\sum_n \bar P(A_n) < \infty$. Fix $\varepsilon > 0$ and, for each $n$, choose $(H^{n,m})_m \subseteq \mathcal H_{\lambda_n}$ with $\lambda_n = \bar P(A_n) + \varepsilon 2^{-n-1}$ and $\liminf_m (\lambda_n + (H^{n,m} \cdot S)_T) \ge 1_{A_n}$. Then $G^m = \sum_{n=0}^m H^{n,m}$ is a simple strategy in $\mathcal H_\lambda$ with $\lambda = \sum_n \bar P(A_n) + \varepsilon$, since each $\lambda_n + (H^{n,m} \cdot S)_t \ge 0$. For every $k$, dropping the nonnegative terms with $n > k$ and using the superadditivity of $\liminf$,

$$\liminf_{m} (\lambda + (G^m \cdot S)_T) \ge \sum_{n=0}^k \liminf_m (\lambda_n + (H^{n,m} \cdot S)_T) \ge 1_{A_0 \cup \cdots \cup A_k}.$$

The left side does not depend on $k$, so it dominates $1_{\bigcup_n A_n}$, and $\bar P(\bigcup_n A_n) \le \lambda$. Let $\varepsilon \downarrow 0$.

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>, read from the ISI/BS electronic reprint arXiv:1311.6187v4, which differs from the original only in pagination and typographic detail: Section 2.1, Lemma 2.3 and its proof.
