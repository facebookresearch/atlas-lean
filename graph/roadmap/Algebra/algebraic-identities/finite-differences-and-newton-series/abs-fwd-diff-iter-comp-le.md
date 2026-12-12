# Finite differences of a composition with a power series

Let $n,t,B\in\mathbb N$,
$n\ge1$ and $B\ge3$. For real $a\ge0$, put $w_j=a^j j^{Bj}$, with $0^0=1$.
Let $\rho,Q,R,\varepsilon$ be real with $R\ge0$, $0\le\varepsilon\le\rho$ and $6R\varepsilon\le1$.
Suppose the real series $\sum_{k=0}^\infty c_k y^k$ converges to $f(y)$ for $|y|\le\rho$,
where $f:\mathbb R\to\mathbb R$ and $|c_k|\le QR^k$ for every $k\in\mathbb N$.
Let $\Delta$ be the unit forward difference. If $u:\mathbb N\to\mathbb R$ satisfies
$|\Delta^j u(t+s)|\le\varepsilon w_j$ for $j,s\in\mathbb N$ with $j+s\le n$,
then $|\Delta^n(f\circ u)(t)|\le6QR\varepsilon w_n$.

## Sources

- C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General Games*, NeurIPS 2021; numbering of arXiv:2108.06924v2 (the version read), Lemma 4.5 (the boundedness chain rule, for functions of several variables with bounded Taylor coefficients); this one-variable form and its constants are derived here.
