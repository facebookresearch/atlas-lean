# Harbrecht-Peters-Schneider Pivoted Cholesky Convergence

After $m$ steps, pivoted Cholesky on an $n\times n$ positive semidefinite matrix has trace error at most $4^m(n-m)\lambda_m$, so if $4^m\lambda_m$ decays exponentially the rank needed for trace accuracy $\varepsilon$ grows only like $\log(n/\varepsilon)$.

Let $A\in\mathbb{R}^{n\times n}$ be symmetric positive semidefinite with eigenvalues $\lambda_1\ge\lambda_2\ge\dots\ge\lambda_n\ge0$. Run pivoted Cholesky with the largest residual diagonal entry as pivot: $R^{(0)}=A$, $p_k$ maximizing $R^{(k-1)}_{ii}$, $\ell_k=R^{(k-1)}e_{p_k}/\sqrt{R^{(k-1)}_{p_kp_k}}$, $R^{(k)}=R^{(k-1)}-\ell_k\ell_k^{\top}$, and put $A_m=\sum_{k=1}^{m}\ell_k\ell_k^{\top}$. Let $1\le m<n$ be such that the first $m$ pivots are positive. Then the pivots are nonincreasing, $A-A_m=R^{(m)}\succeq0$, and

$$
\operatorname{trace}(A-A_m)\le4^m\,(n-m)\,\lambda_m .
$$

Consequently, if there are constants $C,b>0$ with $4^m\lambda_m\le Ce^{-bm}$ for all $m$, then $\operatorname{trace}(A-A_m)\le C\,n\,e^{-bm}$, and $\operatorname{trace}(A-A_m)\le\varepsilon$ holds as soon as

$$
m\ge\frac1b\log\frac{Cn}{\varepsilon}.
$$

Since the best rank-$(m-1)$ approximation of $A$ has trace error $\sum_{k\ge m}\lambda_k\ge\lambda_m$, the bound compares pivoted Cholesky with the optimal low-rank error up to the factor $4^m(n-m)$, and the factor $4^m$ cannot be removed in general.

## Context

This gives a rigorous rank estimate for Cholesky compression of smooth kernels and of the two-electron integral matrix in quantum chemistry. It explains the exponential convergence observed when the matrix eigenvalues decay fast, as for analytic kernels.

## Depends on

None.

## Proof depends on

None.

## Expansion

After permuting pivots to the leading positions, the leading $m\times m$ block satisfies $A_{11}=L_{11}L_{11}^{\top}$ with $L_{11}$ lower triangular and diagonal $\sqrt{\text{pivots}}$, so $\lambda_m(A_{11})^{-1}=\|L_{11}^{-1}\|_2^2$. The worst-case bound for inverse triangular factors produced by complete pivoting gives $\|L_{11}^{-1}\|_2^2\le(4^m+6m-1)/(9\ell_{mm}^2)$, hence $\ell_{mm}^2\le4^m\lambda_m(A_{11})$, and Cauchy interlacing (Courant-Fisher) gives $\lambda_m(A_{11})\le\lambda_m(A)$. Every remaining diagonal entry of the residual is at most the last pivot $\ell_{mm}^2$, so the trace of the $(n-m)$-dimensional residual is at most $(n-m)\ell_{mm}^2$. Prerequisites are the Schur complement lemma, the norm bound for unit-diagonally-dominant triangular inverses under complete pivoting, and the Courant-Fisher interlacing theorem.

## Sources

- H. Harbrecht, M. Peters and R. Schneider, On the low-rank approximation by the pivoted Cholesky decomposition, Appl. Numer. Math. 62 (2012) 428-440. [doi:10.1016/j.apnum.2011.10.001](https://doi.org/10.1016/j.apnum.2011.10.001)
