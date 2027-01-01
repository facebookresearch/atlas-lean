# Real Gaussian PhaseLift certificates simultaneously for all directions

There are positive absolute constants $C,c_1,\gamma$ such that the following holds for positive integers $n,m$ with $m\ge Cn$. Draw $a_1,\ldots,a_m$ independently from $\mathcal N(0,I_n)$. With probability at least $1-c_1e^{-\gamma m}$, every unit vector $u\in\mathbb R^n$ admits a vector $\lambda\in\mathbb R^m$, which may depend on $u$, such that, for $Q=I_n-uu^\top$ and $Y=\sum_{i=1}^m\lambda_i a_i a_i^\top$,

$$
\max_{1\le i\le m}|\lambda_i|\le \frac7m,\qquad QYQ\preceq -Q,\qquad \|Y-QYQ\|_F\le \frac12.
$$

The order $B\preceq D$ means that $D-B$ is positive semidefinite. The Frobenius norm $\|\cdot\|_F$ is the square root of the sum of the squared matrix entries.

## Depends on

None.

## Proof depends on

- [Real Gaussian PhaseLift certificate for a fixed signal](phaselift-fixed-signal-gaussian-certificate.md)

## Sources

- E. J. Candès and X. Li, "Solving quadratic equations via PhaseLift when there are about as many equations as unknowns", Found. Comput. Math. 14 (2014), 1017–1026, doi:10.1007/s10208-013-9162-z; arXiv:1208.6247v2, Section 2.2, Corollary 2.4.
