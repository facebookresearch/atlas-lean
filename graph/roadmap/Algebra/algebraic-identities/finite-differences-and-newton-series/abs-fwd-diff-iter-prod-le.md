# Finite differences of a product

Let $\Delta$ be the unit forward difference.
Fix $k,n,t,B\in\mathbb N$ with $B\ge2$ and real $a\ge0$. Put $w_j=a^j j^{Bj}$, with $0^0=1$.
For each $0\le r\lt k$, take $f_r:\mathbb N\to\mathbb R$ and real $\beta_r,\varepsilon_r$
with $\varepsilon_r\ge0$. Assume $|f_r(t+s)|\le\beta_r$ for $s\in\mathbb N$ with $s\le n$,
and $|\Delta^j f_r(t+s)|\le\varepsilon_r w_j$ for $j,s\in\mathbb N$ with $j\ge1$ and $j+s\le n$.
Then $|\Delta^n(\prod_r f_r)(t)|\le w_n\prod_r(\beta_r+2\varepsilon_r)$.
The case $B\ge3$ is a special case.

## Sources

- C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General Games*, NeurIPS 2021; numbering of arXiv:2108.06924v2 (the version read), Lemmas B.2, 4.6 and B.4 (a product rule for finite differences and a bound on the resulting sum); this form and its constants are derived here.
