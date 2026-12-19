# Elliptical potential bound for positive semidefinite increments

Let $d \ge 1$, and let $X_1, \dots, X_T$ be positive semidefinite $d \times d$ matrices with $\operatorname{tr}(X_t) \le 1$ for every $t$. Set $M_0 = I_{d \times d}$ and $M_t = M_{t-1} + X_t$. Then

$$
\sum_{t=1}^{T} \operatorname{tr}\big(X_t M_{t-1}^{-1}\big) \le 2d \log\Big(1 + \frac{T}{d}\Big).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Appendix F, Lemma 26 (Elliptical Potential Lemma) with $\lambda = 1$, and its proof. <https://arxiv.org/abs/2006.10814v2>
