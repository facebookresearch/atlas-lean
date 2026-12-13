# Elliptical potential bound for positive semidefinite increments

Let $d\ge1$ and $\lambda>0$, let $X_1,\dots,X_T$ be real symmetric positive semidefinite $d\times d$ matrices with $\operatorname{tr}X_t\le1$, and let $M_t=\lambda I+\sum_{s\le t}X_s$ for $0\le t\le T$. Then

$$
\sum_{t=1}^T\operatorname{tr}\bigl(X_tM_{t-1}^{-1}\bigr)\le\Bigl(1+\frac1\lambda\Bigr)\log\frac{\det M_T}{\det M_0}\le\Bigl(1+\frac1\lambda\Bigr)d\log\Bigl(1+\frac T{d\lambda}\Bigr).
$$

For matrices $X_t=a_ta_t^{\mathsf T}$ of rank one, with each term of the sum capped at $1$, see the [elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md).

## Depends on

None.

## Proof depends on

- [AM–GM inequality for real positive semidefinite matrices over an arbitrary finite index type](../../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/det-le-pow-trace-div-card.md)

## Expansion

A good expansion compares one term of the sum with the logarithm of the determinant ratio $\det M_t/\det M_{t-1}$ through the eigenvalues of $M_{t-1}^{-1/2}X_tM_{t-1}^{-1/2}$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), numbers from arXiv:2006.10814v2, <https://arxiv.org/abs/2006.10814v2>, Appendix F, Lemma 26 and its proof, there with $\log(1+T/d)$, which agrees with the bound here for $\lambda=1$. The form given here and its proof are derived here.
