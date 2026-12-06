# Global Lipschitz upper bound for $\ell_2$ self-attention

Replacing dot-product scores by negative squared Euclidean distances with tied query-key weights makes self-attention globally Lipschitz, with $\ell_2$ constant $O(\sqrt{n}\log n)$ and $\ell_\infty$ constant $O(\log n)$.

Let $n \ge 2$, $d \ge 1$, and $d_k \ge 1$ be integers, and let $W_Q \in \mathbb{R}^{d \times d_k}$ and $W_V \in \mathbb{R}^{d \times d_v}$ be weight matrices. Define the single-head **$\ell_2$ self-attention** layer (with tied query-key projection $W_K = W_Q$, scaled matrix $A = W_Q W_Q^\top / \sqrt{d_k}$, and output projection $W_V$) by

$$
F_{L^2}(X) = P(X) X A W_V, \qquad P_{ij}(X) = \frac{\exp\!\left(-\dfrac{\|(x_i - x_j)^\top W_Q\|_2^2}{\sqrt{d_k}}\right)}{\sum_{m=1}^{n} \exp\!\left(-\dfrac{\|(x_i - x_m)^\top W_Q\|_2^2}{\sqrt{d_k}}\right)}.
$$

Let $\phi(c) = c e^{c + 1}$ for $c > 0$, so that $\phi^{-1}(n - 1) = W_0\bigl((n - 1)/e\bigr) = O(\log n)$ via the principal Lambert $W$ branch.

Then $F_{L^2}$ is globally Lipschitz on $\mathbb{R}^{n \times d}$ (Kim, Papamakarios, and Mnih, Theorem 3.2):

1. **$\ell_2$ (Frobenius) Lipschitz bound.** For all $X, Y \in \mathbb{R}^{n \times d}$,

    $$
    \operatorname{Lip}_2(F_{L^2}) \le \frac{\sqrt{n}}{\sqrt{d_k}} \bigl(4 \phi^{-1}(n - 1) + 1\bigr) \|W_Q\|_2^2 \|W_V\|_2 = O\bigl(\sqrt{n} \log n\bigr).
    $$

2. **$\ell_\infty$ Lipschitz bound.** With respect to the entrywise $\ell_\infty$ norm,

    $$
    \operatorname{Lip}_\infty(F_{L^2}) \le \left(4 \phi^{-1}(n - 1) + \frac{1}{\sqrt{d_k}}\right) \|W_Q\|_\infty \|W_Q^\top\|_\infty \|W_V^\top\|_\infty = O(\log n).
    $$

For multi-head $\ell_2$ self-attention with $H$ heads ($d_k = D / H$) and output matrix $W^O$, the proof in Appendix F replaces $\|W_Q\|_2^2 \|W_V\|_2$ by $\|W^O\|_2 \sqrt{\sum_h \|W^{Q,h}\|_2^4 \|W^{V,h}\|_2^2}$.

## Depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Softmax Jacobian and exact $\ell_2$ Lipschitz constant](softmax-jacobian-and-lipschitz-constant.md)
- [Dot-product self-attention is not globally Lipschitz](dot-product-self-attention-not-globally-lipschitz.md)

## Proof depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Softmax Jacobian and exact $\ell_2$ Lipschitz constant](softmax-jacobian-and-lipschitz-constant.md)
- [Dot-product self-attention is not globally Lipschitz](dot-product-self-attention-not-globally-lipschitz.md)

## Sources

- H. Kim, G. Papamakarios, and A. Mnih, *The Lipschitz constant of self-attention*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 5562–5571, Theorem 3.2 and Appendix F (Equations (34)–(35)). <https://proceedings.mlr.press/v139/kim21i.html>
