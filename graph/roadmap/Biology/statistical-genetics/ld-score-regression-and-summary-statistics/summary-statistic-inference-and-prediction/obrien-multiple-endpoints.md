# O'Brien's OLS and GLS tests for multiple endpoints

For $K$ endpoint statistics jointly normal with a common standardized effect and known correlation, O'Brien's ordinary and generalized least-squares combinations are standard normal under the null, and the generalized one gives the uniformly most powerful one-sided test.

Let $K\ge1$ and let $z=(z_1,\dots,z_K)\sim N(\delta\mathbf{1},R)$ be standardized endpoint statistics with known positive definite correlation matrix $R$ and common standardized effect $\delta\in\mathbb{R}$ (in applications this is the limiting Gaussian experiment).

**Theorem (O'Brien, 1984).** Under the hypotheses above the statistics

$$
T_{\mathrm{OLS}}=\frac{\mathbf{1}^\top z}{\sqrt{\mathbf{1}^\top R\mathbf{1}}},\qquad T_{\mathrm{GLS}}=\frac{\mathbf{1}^\top R^{-1}z}{\sqrt{\mathbf{1}^\top R^{-1}\mathbf{1}}}
$$

are exactly standard normal under $\delta=0$. In this Gaussian experiment the log likelihood ratio of $N(\delta\mathbf{1},R)$ to $N(0,R)$ is $\delta\,\mathbf{1}^\top R^{-1}z-\tfrac12\delta^2\mathbf{1}^\top R^{-1}\mathbf{1}$, so by the Neyman–Pearson lemma rejecting when $T_{\mathrm{GLS}}>\Phi^{-1}(1-\alpha)$ is uniformly most powerful for $\delta=0$ against $\delta>0$; for statistics that are only asymptotically normal these properties hold in the limit.

## Depends on

None.

## Proof depends on

- [Gauss–Markov covariance minimality](../../../../Probability/linear-models-multivariate/gauss-markov-covariance-minimality.md)
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiple endpoints with correlated statistics.
2. OLS and GLS combination statistics.
3. Null laws and local optimality.

## Sources

- [P. C. O'Brien, *Procedures for comparing samples with multiple endpoints*, Biometrics 40 (1984), 1079-1087](https://doi.org/10.2307/2531158)
