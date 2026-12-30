# Stability of the weighted distance to matrices of bounded rank

Let $n,r\ge 1$ and $0\le k<\min(n,r)$ be integers. Write $M_{\le k}=\{G\in\mathbb R^{n\times r}:\operatorname{rank}G\le k\}$ and let $\operatorname{vec}$ stack columns. For $X\in\mathbb R^{n\times r}$ and a real symmetric positive definite $nr\times nr$ matrix $W$, put

$$
q_k(X,W)=\inf_{G\in M_{\le k}}\operatorname{vec}(X-G)^{\mathsf T} W\operatorname{vec}(X-G).
$$

The infimum is attained, $q_k$ is jointly continuous in $(X,W)$, and $q_k(X,W)=0$ exactly when $X\in M_{\le k}$.

Let $0<a\le b$ and let $W,U$ be symmetric weights such that for both $A=W$ and $A=U$,

$$
a\|z\|^2\le z^{\mathsf T}Az\le b\|z\|^2\qquad(z\in\mathbb R^{nr}).
$$

For every $F\in M_{\le k}$ and every minimizer $G$ for $q_k(X,W)$,

$$
\|G-F\|_F\le (1+\sqrt{b/a})\|X-F\|_F,
\qquad
|q_k(X,W)-q_k(X,U)|\le \frac ba\|W-U\|_{\mathrm{op}}\|X-F\|_F^2.
$$

Here $\|X\|_F=\|\operatorname{vec}X\|$ is the Frobenius norm, $\|\cdot\|$ is Euclidean and $\|\cdot\|_{\mathrm{op}}$ is its induced operator norm. The bounds hold simultaneously for all such weights, with no uniqueness assumption on the minimizer.

## Depends on

- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Vectorization of a matrix](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/vec.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Quadratic form of a real square matrix](../../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md)

## Proof depends on

- [Lower semicontinuity of matrix rank](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/is-open-set-of-le-rank.md)
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md)
- [Attainment of the minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Attainment of the maximum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- The attainment, continuity, zero set and uniform bounds for the rank-at-most constraint are derived here.
- F. Portier and B. Delyon, *Bootstrap Testing of the Rank of a Matrix via Least Squared Constrained Estimation*, [arXiv:1301.0768v1](https://arxiv.org/abs/1301.0768v1) (2013), pp. 1–2, (1) and (7), for column stacking and the quadratic objective only. This preprint uses an exact-rank constraint in (7).
