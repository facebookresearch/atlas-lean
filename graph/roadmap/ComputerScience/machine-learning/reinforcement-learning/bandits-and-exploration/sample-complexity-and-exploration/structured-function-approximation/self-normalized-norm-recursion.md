# One-step recursion for the norm of a noise sum in the inverse Gram matrix

Let $Z$ be a symmetric positive definite real $d \times d$ matrix, let $u, x \in \mathbb R^d$ and $\eta \in \mathbb R$, and let $Z' = Z + x x^{\mathsf T}$. Write $\lVert u \rVert_{B}^2 = u^{\mathsf T} B u$, and let $\omega = \lVert x \rVert_{Z^{-1}}$ and $c = x^{\mathsf T} Z^{-1} u$. Then

$$
\lVert u + \eta x \rVert_{Z'^{-1}}^2 = \lVert u \rVert_{Z^{-1}}^2 + \frac{2 \eta c + \eta^2 \omega^2 - c^2}{1 + \omega^2} .
$$

In particular

$$
\lVert u + \eta x \rVert_{Z'^{-1}}^2 \le \lVert u \rVert_{Z^{-1}}^2 + \frac{2 \eta c}{1 + \omega^2} + \eta^2 \min\{1, \omega^2\} , \qquad |c| \le \omega\, \lVert u \rVert_{Z^{-1}} .
$$

With $Z = Z_{t-1}$, $x = x_t$, $\eta = \eta_t$ and $u = \sum_{i < t} x_i \eta_i$ this is the step from $t - 1$ to $t$ for the norm of a noise sum in the inverse of a regularized Gram matrix.

## Depends on

None.

## Proof depends on

- [Sherman–Morrison applied to the candidate marker](../../../../../../Biology/statistical-genetics/mixed-models-and-correction-for-confounding/proximal-contamination-in-mixed-model-associatio/inv-add-smul-vec-mul-vec-mul-vec.md), for $Z'^{-1} x$

## Expansion

A good expansion computes $Z'^{-1} x$ and $Z'^{-1} u$ by the formula of Sherman and Morrison.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", arXiv:2012.08507v2, <https://arxiv.org/abs/2012.08507v2>, Appendix B.1 (not read; unverified), for the use of rank-one updates in the proof of a Bernstein-type bound.

The statement and its proof are derived here.
