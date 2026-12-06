# Completeness of the coefficient series space

For unit vectors $(a_j)$ in a real or complex Banach space $E$, the space $F_a$ of convergent ordered coefficient series with the supremum-of-partial-sums norm is complete.

## Proof sketch

Put $S_0=0$. Since $\|a_j\|=1$, the identity $\eta_j a_j=S_j\eta-S_{j-1}\eta$ gives $|\eta_j|\le 2\|\eta\|_{F_a}$. Thus a norm-Cauchy sequence $(\eta^{(r)})$ has Cauchy scalar coordinates. Take their limits $\eta_j$. For any $\epsilon>0$, choose $r_0$ so that $\|\eta^{(r)}-\eta^{(r_0)}\|_{F_a}\le\epsilon$ for all sufficiently large $r$, and pass to the limit in each finite prefix. Thus $\|S_k(\eta-\eta^{(r_0)})\|\le\epsilon$ for every $k$. The tail between two prefixes of $\eta$ is consequently bounded by $2\epsilon$ plus the corresponding tail of the convergent series for $\eta^{(r_0)}$. The limiting prefixes are Cauchy in $E$; completeness gives their limit. The uniform prefix estimate then proves norm convergence in $F_a$.

## Depends on

- [The coefficient series space](coefficient-series-space.md)

## Sources

- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, Theorem 1.2, Banach-space assertion following the coefficient norm on p. 5.
