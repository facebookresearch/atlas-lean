# Conformal risk control for monotone bounded loss functions

For exchangeable calibration and test losses $L_i(\lambda) \le B$ that are non-increasing and right-continuous in a threshold $\lambda$, calibrating the conservative empirical risk $(n \hat{R}_n(\lambda) + B)/(n + 1) \le \alpha$ guarantees $\mathbb{E}[L_{n+1}(\hat{\lambda})] \le \alpha$.

Let $n \ge 1$, $B \in \mathbb{R}$, and $\alpha \in (-\infty, B)$, and let $\Lambda \subseteq \mathbb{R}$ satisfy $\lambda_{\max} = \sup \Lambda \in \Lambda$. Let $L_1, \dots, L_{n+1} : \Lambda \to (-\infty, B]$ be exchangeable random functions such that, almost surely, each $L_i$ is non-increasing, right-continuous, and satisfies $L_i(\lambda_{\max}) \le \alpha$ (for instance $L_i(\lambda_{\max}) = 0$).

Write the empirical calibration risk $\hat{R}_n(\lambda) = \frac{1}{n} \sum_{i=1}^{n} L_i(\lambda)$ and select the threshold

$$
\hat{\lambda} = \inf\left\{\lambda \in \Lambda : \frac{n}{n + 1}\, \hat{R}_n(\lambda) + \frac{B}{n + 1} \le \alpha\right\},
$$

with the convention $\hat{\lambda} = \lambda_{\max}$ if the set is empty.

Then the test loss satisfies the finite-sample expected risk guarantee (Angelopoulos et al., ICLR 2024, Theorem 1):

$$
\mathbb{E}\bigl[L_{n+1}(\hat{\lambda})\bigr] \le \alpha.
$$

Taking $B = 1$ and $L_i(\lambda) = \mathbf{1}_{Y_i \notin C_\lambda(X_i)}$ for nested prediction sets $C_\lambda(X_i)$ increasing in $\lambda$ recovers split conformal coverage as a special case.

**Proof.** Define the permutation-invariant threshold $\tilde{\lambda} = \inf\bigl\{\lambda \in \Lambda : \frac{1}{n+1}\sum_{i=1}^{n+1} L_i(\lambda) \le \alpha\bigr\}$ (taking $\lambda_{\max}$ if empty). Since $L_{n+1}(\lambda) \le B$ everywhere, $\frac{1}{n+1}\sum_{i=1}^{n+1} L_i(\lambda) \le \frac{n}{n+1}\hat{R}_n(\lambda) + \frac{B}{n+1}$, hence $\tilde{\lambda} \le \hat{\lambda}$. By monotonicity of $L_{n+1}$, right-continuity, and exchangeability of $(L_1, \dots, L_{n+1})$ together with symmetry of $\tilde{\lambda}$, $\mathbb{E}[L_{n+1}(\hat{\lambda})] \le \mathbb{E}[L_{n+1}(\tilde{\lambda})] = \mathbb{E}\bigl[\frac{1}{n+1}\sum_{i=1}^{n+1} L_i(\tilde{\lambda})\bigr] \le \alpha$.

## Depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Proof depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Sources

- A. N. Angelopoulos, S. Bates, A. Fisch, L. Lei, and T. Schuster, *Conformal risk control*, Proceedings of the 12th International Conference on Learning Representations (ICLR 2024), Theorem 1. <https://proceedings.iclr.cc/paper_files/paper/2024/file/f3549ef9b5ff520a7e41ff3cc306ab2b-Paper-Conference.pdf>
