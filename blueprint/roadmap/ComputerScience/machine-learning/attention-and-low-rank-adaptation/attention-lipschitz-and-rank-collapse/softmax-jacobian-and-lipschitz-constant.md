# Softmax Jacobian

The softmax map $p(z) = \operatorname{softmax}(z)$ on $\mathbb{R}^n$ has symmetric positive semidefinite Jacobian $\operatorname{diag}(p) - p p^\top$.

Let $n \ge 2$ be an integer, and let $p : \mathbb{R}^n \to \Delta_{n-1}$ be the softmax map

$$
p_i(z) = \frac{e^{z_i}}{\sum_{j=1}^{n} e^{z_j}}, \qquad i \in \{1, \dots, n\}.
$$

At every $z \in \mathbb{R}^n$ the Jacobian matrix $Dp(z) \in \mathbb{R}^{n \times n}$ is symmetric positive semidefinite and given by

$$
Dp(z) = \operatorname{diag}(p(z)) - p(z) p(z)^\top.
$$

Sources:
- H. Kim, G. Papamakarios, and A. Mnih, _The Lipschitz constant of self-attention_, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1. https://proceedings.mlr.press/v139/kim21i.html

## Expansion

Statement prerequisites:

- [Softmax](../softmax-attention-basics/softmax.md)
- [Softmax weights are nonnegative](../softmax-attention-basics/softmax-nonneg.md)
- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)

Proof prerequisites:

- [Softmax](../softmax-attention-basics/softmax.md)
- [Softmax weights are nonnegative](../softmax-attention-basics/softmax-nonneg.md)
- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)

## Sources

- H. Kim, G. Papamakarios, and A. Mnih, *The Lipschitz constant of self-attention*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1. <https://proceedings.mlr.press/v139/kim21i.html>
