# Real Gaussian PhaseLift certificate for a fixed signal

There are positive absolute constants $C,c_1,\gamma$ such that the following holds for positive integers $n,m$ with $m\ge Cn$. Fix a unit vector $u\in\mathbb R^n$, let $Q=I_n-uu^\top$, and draw $a_1,\ldots,a_m$ independently from $\mathcal N(0,I_n)$. With probability at least $1-c_1e^{-\gamma m}$, there is a vector $\lambda\in\mathbb R^m$ such that the measurement adjoint image $Y=\sum_{i=1}^m\lambda_i a_i a_i^\top$ satisfies

$$
\max_{1\le i\le m}|\lambda_i|\le \frac7m,\qquad
\left\|QYQ+\frac{17}{10}Q\right\|_{\mathrm{op}}\le \frac1{10},\qquad
\|Y-QYQ\|_F\le \frac3{20}.
$$

Here $\|\cdot\|_{\mathrm{op}}$ is the operator norm induced by the Euclidean norm, and $\|\cdot\|_F$ is the Frobenius norm, the square root of the sum of the squared matrix entries.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. J. Candès and X. Li, "Solving quadratic equations via PhaseLift when there are about as many equations as unknowns", Found. Comput. Math. 14 (2014), 1017–1026, doi:10.1007/s10208-013-9162-z; arXiv:1208.6247v2, Section 2.1, Lemma 2.3.
