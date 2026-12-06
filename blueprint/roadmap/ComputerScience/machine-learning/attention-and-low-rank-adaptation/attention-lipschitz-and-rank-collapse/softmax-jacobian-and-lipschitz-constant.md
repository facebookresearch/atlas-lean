# Softmax Jacobian and exact $\ell_2$ Lipschitz constant

The inverse-temperature softmax map $p(z) = \operatorname{softmax}(\beta z)$ on $\mathbb{R}^n$ has symmetric positive semidefinite Jacobian $\beta(\operatorname{diag}(p) - p p^\top)$ and exact $\ell_2$ Lipschitz constant $\beta/2$.

Let $n \ge 2$ be an integer, let $\beta > 0$, and let $p : \mathbb{R}^n \to \Delta_{n-1}$ be the scaled softmax map

$$
p_i(z) = \frac{e^{\beta z_i}}{\sum_{j=1}^{n} e^{\beta z_j}}, \qquad i \in \{1, \dots, n\}.
$$

1. **Exact Jacobian.** The map $p$ is $C^\infty$ on $\mathbb{R}^n$, and at every $z \in \mathbb{R}^n$ its Jacobian matrix $Dp(z) \in \mathbb{R}^{n \times n}$ is symmetric positive semidefinite and given by

    $$
    Dp(z) = \beta \bigl(\operatorname{diag}(p(z)) - p(z) p(z)^\top\bigr).
    $$

    In particular, $\mathbf{1} = (1, \dots, 1)^\top \in \ker Dp(z)$.

2. **Exact $\ell_2$ Lipschitz constant.** For every $z \in \mathbb{R}^n$, the operator norm of the Jacobian satisfies $\|Dp(z)\|_2 \le \beta / 2$, so

    $$
    \|p(z) - p(z')\|_2 \le \frac{\beta}{2} \|z - z'\|_2 \qquad \text{for all } z, z' \in \mathbb{R}^n.
    $$

    Moreover, the constant $\beta / 2$ is sharp: for $n = 2$ it is attained at $z_1 = z_2$, and for $n \ge 3$ it is approached as the supremum along sequences with $p_1 = p_2 \to 1/2$ and $p_3, \dots, p_n \to 0$.

The spectral bound follows in one line from Gershgorin's circle theorem: each row $i$ of $\operatorname{diag}(p) - p p^\top$ has diagonal entry $p_i(1 - p_i)$ and off-diagonal absolute sum $\sum_{j \ne i} p_i p_j = p_i(1 - p_i)$, so every eigenvalue lies in $[0, 2 \max_i p_i(1 - p_i)] \subseteq [0, 1/2]$ (equivalently, softmax is the gradient of $\beta^{-1} \log \sum_j e^{\beta z_j}$, where log-sum-exp has $\beta$-smooth gradient in $\ell_2$, tightened to $\beta / 2$ by the Gershgorin bound).

## Depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Softmax weights are nonnegative](../softmax-attention-basics/softmax-nonneg.md)
- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)

## Proof depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Softmax weights are nonnegative](../softmax-attention-basics/softmax-nonneg.md)
- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)

## Sources

- H. Kim, G. Papamakarios, and A. Mnih, *The Lipschitz constant of self-attention*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 5562–5571, Appendix A (softmax Jacobian). <https://proceedings.mlr.press/v139/kim21i.html>
- A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization 25, SIAM (2017), Chapter 5, Example 5.15 (smoothness of log-sum-exp and softmax Hessian). <https://doi.org/10.1137/1.9781611974997>
- R. A. Horn and C. R. Johnson, *Matrix Analysis* (2nd ed.), Cambridge University Press (2012), Theorem 6.1.1 (Gershgorin circle theorem). <https://doi.org/10.1017/CBO9781139020411>
