# Elliptical potential bound for positive semidefinite increments

Let $d \ge 1$ and $\lambda > 0$, and let $X_1, \dots, X_T$ be positive semidefinite $d \times d$ matrices with $\operatorname{tr}(X_t) \le 1$ for every $t$. Set $M_0 = \lambda I_{d \times d}$ and $M_t = M_{t-1} + X_t$. Then

$$
\sum_{t=1}^{T} \operatorname{tr}\big(X_t M_{t-1}^{-1}\big) \le \Big(1 + \frac1\lambda\Big)\, d \log\Big(1 + \frac{T}{d\lambda}\Big).
$$

For $\lambda \ge 1$ the right side is at most $(1 + 1/\lambda)\, d \log(1 + T/d)$, the bound the source prints. The source's proof drops the term $-d \log \lambda$ of $\log \det M_T - \log \det M_0$, which is nonnegative when $\lambda \le 1$, and the printed bound fails for some $\lambda < 1$: with $d = T = 1$, $X_1 = 1$ and $\lambda = 1/100$ the left side is $100$ and the printed bound is $101 \log 2 \approx 70$. Keeping that term in the source's argument gives the bound stated here. This generalizes the [elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md) for rank-one increments.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Appendix F, Lemma 26 (Elliptical Potential Lemma) and its proof. <https://arxiv.org/abs/2006.10814v2>
