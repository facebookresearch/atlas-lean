# Rank-one residual of token representations

The rank-one residual $\operatorname{res}(X) = X - \mathbf{1} z_X^\top$ measures how far a token matrix $X \in \mathbb{R}^{n \times d}$ lies from a rank-one matrix with identical token rows, quantifying attention rank collapse.

Let $n \ge 1$ and $d \ge 1$ be integers, let $X \in \mathbb{R}^{n \times d}$ be a sequence representation whose rows $x_1^\top, \dots, x_n^\top \in \mathbb{R}^d$ are token embeddings, and let $\mathbf{1} \in \mathbb{R}^n$ be the all-ones column vector.

Dong, Cordonnier, and Loukas measure token matrices with the functional $\|M\|_{1, \infty} = \sqrt{\|M\|_1 \|M\|_\infty}$, where $\|M\|_1 = \max_j \sum_i |M_{ij}|$ and $\|M\|_\infty = \max_i \sum_j |M_{ij}|$; this geometric mean of two induced norms is not itself a matrix norm, since it fails the triangle inequality. The **rank-one residual** of $X$ is

$$
\operatorname{res}(X) = X - \mathbf{1} z_X^\top, \qquad z_X \in \arg\min_{z \in \mathbb{R}^d} \|X - \mathbf{1} z^\top\|_{1, \infty}.
$$

As a convention of this page, not stated in the source, for a matrix norm $\|\cdot\|$ on $\mathbb{R}^{n \times d}$ the residual for that norm is defined the same way, with $\|\cdot\|$ in place of $\|\cdot\|_{1, \infty}$.

We have $\operatorname{res}(X) = 0$ if and only if all $n$ token rows of $X$ are identical ($x_1 = \dots = x_n$), i.e. $X$ has rank at most $1$ with constant columns. Moreover, for every row-stochastic attention matrix $P \in \mathbb{R}^{n \times n}$ ($P \mathbf{1} = \mathbf{1}$), $P(\mathbf{1} z^\top) = \mathbf{1} z^\top$, so the rank-one subspace $\{ \mathbf{1} z^\top : z \in \mathbb{R}^d \}$ is invariant under every self-attention head.

## Depends on

- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)
- [Attention outputs lie in the convex hull of the values](../softmax-attention-basics/attn-mem-convex-hull.md)

## Proof depends on

- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)
- [Attention outputs lie in the convex hull of the values](../softmax-attention-basics/attn-mem-convex-hull.md)

## Sources

- Y. Dong, J.-B. Cordonnier, and A. Loukas, *Attention is not all you need: pure attention loses rank doubly exponentially with depth*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 2793–2803, Section 2.1. <https://proceedings.mlr.press/v139/dong21a.html>
