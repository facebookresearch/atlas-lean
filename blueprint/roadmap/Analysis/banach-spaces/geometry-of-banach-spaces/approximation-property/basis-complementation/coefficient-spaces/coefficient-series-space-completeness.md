# Completeness of the coefficient series space

The normed space $F_a$ is complete.

## Proof sketch

A norm-Cauchy sequence $(\eta^{(r)})$ has Cauchy scalar coordinates: the difference of consecutive prefixes is $(\eta_j^{(r)}-\eta_j^{(s)})a_j$, whose norm is at most $2\|\eta^{(r)}-\eta^{(s)}\|_{F_a}$, and $\|a_j\|=1$. Take their limits $\eta_j$. For any $\epsilon>0$, choose $r_0$ so that $\|\eta^{(r)}-\eta^{(r_0)}\|_{F_a}\le\epsilon$ for all sufficiently large $r$, and pass to the limit in each finite prefix. Thus $\|S_k(\eta-\eta^{(r_0)})\|\le\epsilon$ for every $k$. The tail between two prefixes of $\eta$ is consequently bounded by $2\epsilon$ plus the corresponding tail of the convergent series for $\eta^{(r_0)}$. The limiting prefixes are Cauchy in $E$; completeness gives their limit. The uniform prefix estimate then proves norm convergence in $F_a$.

## Depends on

- [The coefficient series space](coefficient-series-space.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Banach-space assertion after the norm definition, printed p. 5; full standard argument expanded here.
