# Uniform $L^2$ convergence of dyadic squared-increment sums

Let $M$ be a real martingale with continuous paths for a filtration satisfying the usual conditions, and suppose $|M_t|\le K$ for every $t\ge0$ outside a single null set, with $K>0$. For $n\ge0$ and $t\ge0$, put

$$
Q_t^n=\sum_{j\ge0}\bigl(M_{t\wedge(j+1)2^{-n}}-M_{t\wedge j2^{-n}}\bigr)^2.
$$

Only finitely many terms are nonzero, and the final interval is truncated at $t$. For every $T>0$,

$$
\lim_{n,m\to\infty}\mathbb E\!\left[\sup_{0\le t\le T}|Q_t^n-Q_t^m|^2\right]=0.
$$

Thus the sums converge in $L^2(\Omega;C([0,T]))$, with the supremum norm on $C([0,T])$. The limits on nested horizons agree on their common interval.

## Proof depends on

- [Uniform second-moment bound for dyadic squared increments](dyadic-squared-increment-sum-second-moment.md)
- [Orthogonality of martingale increments](../../square-integrable-martingales/integral-sub-mul-eq-zero.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Proof outline

Telescoping the squares shows that $M_t^2-M_0^2-Q_t^n$ is twice the martingale transform that weights each grid increment by the value of $M$ at its left endpoint. In particular, $Q^n-Q^m$ is a continuous martingale. For $m\ge n$, use the mesh $2^{-m}$ for both transforms and include $T$ as their common terminal point. The differences of the left-endpoint values are bounded pathwise by the modulus of continuity $\omega_M(2^{-n};[0,T])=\sup_{s,t\in[0,T],\,|s-t|\le2^{-n}}|M_s-M_t|$.

Orthogonality of the weighted increments and Cauchy–Schwarz give

$$
\mathbb E|Q_T^n-Q_T^m|^2
\le4\bigl(\mathbb E[\omega_M(2^{-n};[0,T])^4]\bigr)^{1/2}\bigl(\mathbb E[(Q_T^m)^2]\bigr)^{1/2}.
$$

Apply the second-moment bound to the martingale $M-M_0$, which starts at zero, has the same increments as $M$, and is bounded in absolute value by $2K$. This bounds the second factor uniformly in $m$. The first tends to zero by continuity and dominated convergence. Doob's inequality upgrades the terminal estimate to the supremum estimate. Completeness gives the limit, and restriction to a smaller horizon is a contraction for this norm, proving compatibility.

## Sources

- Dexter Chua, *Part III — Stochastic Calculus and Applications*, [§2.4, Quadratic variation](https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), bounded-martingale case, including the dyadic martingale transform and its $L^2$ supremum convergence.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), [quadratic variation of continuous martingales](https://link.springer.com/book/10.1007/978-3-662-06400-9) (general context).
