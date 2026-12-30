# Consistency of the minimum-distance rank test

Fix positive integers $n,r$, an integer $0\le k<\min(n,r)$ and $F\in\mathbb R^{n\times r}$ with $\operatorname{rank}F>k$. For positive integers $L$ let $\widehat F_L$ be random real $n\times r$ matrices and $\widehat V_L$ random real symmetric $nr\times nr$ matrices. Assume, with column stacking and symmetric positive definite $V$,

$$
\sqrt L\,\operatorname{vec}(\widehat F_L-F)\xrightarrow{d}\mathcal N(0,V),
\qquad \widehat V_L\xrightarrow{P}V.
$$

Write $q_k(X,W)$ for the [minimum squared distance to matrices of rank at most $k$](weighted-distance-to-bounded-rank-matrices.md) in the weight $W$. Set $D_L=L\,q_k(\widehat F_L,\widehat V_L^{-1})$ when $\widehat V_L$ is positive definite and use any measurable real value otherwise. Then

$$
\frac{D_L}{L}\xrightarrow{P}q_k(F,V^{-1})>0,
\qquad \Pr(D_L>c)\longrightarrow 1\quad\text{for every fixed }c\in\mathbb R.
$$

This includes $k=0$, for which the limit of $D_L/L$ is $\operatorname{vec}(F)^{\mathsf T}V^{-1}\operatorname{vec}(F)$.

## Depends on

- [Squared weighted distance: continuity and zero set](weighted-distance-to-bounded-rank-matrices.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Vectorization of a matrix](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/vec.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- [Convergence in distribution implies boundedness in probability](../../../../Probability/convergence-of-measures/exists-forall-measure-lt-norm-le-of-tend.md)
- [Continuous mapping for convergence in probability to a constant](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [The inverse of a positive definite matrix is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Rank zero is equivalent to the zero matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-eq-zero-iff.md)

## Sources

- The positive limit and divergence for the closed rank constraint are derived here.
- F. Portier and B. Delyon, *Bootstrap Testing of the Rank of a Matrix via Least Squared Constrained Estimation*, [arXiv:1301.0768v1](https://arxiv.org/abs/1301.0768v1) (2013), pp. 1–2, (1)–(4) and (7), for the alternative and normalization only. Their preprint formulates the minimum in (7) over matrices of exact rank.
