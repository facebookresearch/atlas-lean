# A deterministic PhaseLift matrix error bound from a dual certificate

Let $n,m$ be positive integers, fix $a_1,\ldots,a_m\in\mathbb R^n$, and define $\mathcal A(X)_i=a_i^\top X a_i$ for $1\le i\le m$ on real symmetric $n\times n$ matrices. Suppose that $m^{-1}\|\mathcal A(X)\|_1\le (9/8)\operatorname{tr}(X)$ for every positive semidefinite $X$, and that $m^{-1}\|\mathcal A(X)\|_1\ge 0.94(7/8)\|X\|_{\mathrm{op}}$ for every symmetric $X$ of rank at most two. Fix a nonzero $x\in\mathbb R^n$ and let $Q=I_n-xx^\top/\|x\|_2^2$. Assume there is a vector $\lambda\in\mathbb R^m$ such that $Y=\sum_{i=1}^m\lambda_i a_i a_i^\top$ satisfies $\max_{1\le i\le m}|\lambda_i|\le 7/m$, $QYQ\preceq -Q$, and $\|Y-QYQ\|_F\le 1/2$. Then an absolute constant $K>0$ bounds the error for every real symmetric positive semidefinite $n\times n$ matrix $Z$:

$$
\|Z-xx^\top\|_F\le \frac{K}{m}\|\mathcal A(Z-xx^\top)\|_1.
$$

Here $\|\cdot\|_1$ on $\mathbb R^m$ is the sum of absolute coordinate values, $\|\cdot\|_2$ on $\mathbb R^n$ is the Euclidean norm, $\|\cdot\|_{\mathrm{op}}$ is its induced matrix operator norm, $\|\cdot\|_F$ is the Frobenius norm, and $B\preceq D$ means $D-B$ is positive semidefinite.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. J. Candès and X. Li, "Solving quadratic equations via PhaseLift when there are about as many equations as unknowns", Found. Comput. Math. 14 (2014), 1017–1026, doi:10.1007/s10208-013-9162-z; arXiv:1208.6247v2, Section 2.3, residual-to-matrix estimate in the proof of Theorem 1.3.
