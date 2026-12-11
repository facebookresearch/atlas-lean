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
