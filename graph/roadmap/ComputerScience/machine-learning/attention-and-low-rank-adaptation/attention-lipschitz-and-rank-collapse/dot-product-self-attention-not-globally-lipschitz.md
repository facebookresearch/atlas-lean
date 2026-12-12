# Dot-product self-attention is not globally Lipschitz

Scaled dot-product self-attention $X \mapsto \operatorname{softmax}(X A X^\top) X$ has unbounded Jacobian norm on $\mathbb{R}^{n \times d}$ whenever $n \ge 2$ and $A \ne 0$, so it is not globally Lipschitz for the $\ell_p$ norms.

Let $n \ge 2$ and $d \ge 1$ be integers, and let $A = d_k^{-1/2} W_Q W_K^\top \in \mathbb{R}^{d \times d}$ be a nonzero bilinear score matrix ($A \ne 0$). Consider the scaled dot-product self-attention map $F : \mathbb{R}^{n \times d} \to \mathbb{R}^{n \times d}$ defined by

$$
F(X) = \operatorname{softmax}\!\bigl(X A X^\top\bigr) X,
$$

where $\operatorname{softmax}$ is applied row-wise to the $n \times n$ score matrix $X A X^\top$.

Then $F$ is **not globally Lipschitz** on $\mathbb{R}^{n \times d}$ with respect to the vector $\ell_p$ norm on $\mathbb{R}^{nd}$ for any $p \in [1, \infty]$ (Kim, Papamakarios, and Mnih, Theorem 3.1):

$$
\sup_{X \in \mathbb{R}^{n \times d}} \|DF(X)\|_{\mathrm{op}} = +\infty.
$$

In particular, following Kim, Papamakarios, and Mnih (Theorem 3.1 and Appendix C), evaluating the diagonal Jacobian block $J_{ii} = \partial F_i(X) / \partial x_i$ at an input with $x_i = 0$ yields $J_{ii} = \frac{1}{n} I_d + X^\top P^{(i)} X A^\top$ where $P^{(i)} = \frac{1}{n} I_n - \frac{1}{n^2} \mathbf{1}\mathbf{1}^\top$ is the empirical centering matrix; hence $J_{ii}$ contains the empirical covariance of all $n$ tokens (including $x_i = 0$) multiplied by $A^\top$, which scales quadratically as $t^2$ when the other tokens are scaled by $t \to \infty$.

*Formalization note.* The Lean theorem states the unbounded derivative norm and the absence of a global Lipschitz constant; it does not state the diagonal Jacobian block formula at an input with $x_i = 0$ or its quadratic growth in $t$.

## Expansion

Statement prerequisites:

- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Attention weights](../softmax-attention-basics/attention-weights.md)
- [Softmax Jacobian](softmax-jacobian-and-lipschitz-constant.md)

Proof prerequisites:

- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Attention weights](../softmax-attention-basics/attention-weights.md)
- [Softmax Jacobian](softmax-jacobian-and-lipschitz-constant.md)

## Sources

- H. Kim, G. Papamakarios, and A. Mnih, *The Lipschitz constant of self-attention*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 5562–5571, Theorem 3.1 and Appendix C. <https://proceedings.mlr.press/v139/kim21i.html>
