# Cross-fitted semi-supervised estimator of a mean in high dimensions

Let $p \ge 1$. There are $n$ labeled observations, with covariates $X_1, \dots, X_n \in \mathbb R^{p-1}$ and outcomes $Y_1, \dots, Y_n \in \mathbb R$, and $m$ unlabeled observations, with covariates $X_{n+1}, \dots, X_{n+m} \in \mathbb R^{p-1}$; write $\tilde X_i = (1, X_i^\top)^\top \in \mathbb R^p$. Let $K \in \mathbb N$, let $I_1, \dots, I_K \subseteq \{1, \dots, n\}$ be any sets of labeled indices and $I'_1, \dots, I'_K \subseteq \{n + 1, \dots, n + m\}$ any sets of unlabeled indices, let $J_k = I_k \cup I'_k$, and let $\hat\beta^{(-k)} \in \mathbb R^p$ be any vectors, $k = 1, \dots, K$. The **fold estimates** and the **cross-fitted semi-supervised estimator** of the mean outcome are

$$\hat\theta^{(k)} = \hat\mu^{(k)\top}\hat\beta^{(-k)} + \frac{1}{|I_k|}\sum_{i \in I_k}\big(Y_i - \tilde X_i^\top\hat\beta^{(-k)}\big), \qquad \hat\mu^{(k)} = \frac{1}{|J_k|}\sum_{i \in J_k}\tilde X_i, \qquad \hat\theta = \frac1K\sum_{k=1}^K\hat\theta^{(k)},$$

where an average over an empty set is read as $0$, and $\hat\theta = 0$ when $K = 0$.

## Sources

- Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal inference of the mean", arXiv:1902.00772v2 (2026), Section 2.1, Equation (1) and the aggregated estimator after it, <https://arxiv.org/abs/1902.00772v2>. There the sets $I_k$ have a common size $N$ and split the labeled observations, the sets $I'_k$ split the unlabeled ones, $|J_k| = M$, and $\hat\beta^{(-k)}$ estimates the best linear coefficients from the labeled observations outside $I_k$; arbitrary sets and vectors, and the two conventions, are made explicit here.
- The published version: Biometrika 109(2) (2022), 387–403, <https://doi.org/10.1093/biomet/asab042> (not read; unverified).
