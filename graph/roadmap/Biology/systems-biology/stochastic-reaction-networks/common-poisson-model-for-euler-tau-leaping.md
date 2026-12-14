# Common-Poisson model for Euler tau-leaping

Let $d$ be the number of species, let $K$ be the number of reactions, and index reactions by $k=1,\dots,K$. Write $\nu_k^s\in\mathbb Z_{\ge0}^d$ for the source vector, $\nu_k\in\mathbb Z^d$ for the reaction vector, and $\mathbf 1=(1,\dots,1)^T$. For a system size $V\ge1$, the initial species abundances scale with $V$, and the mass-action rate constants are

$$
c_k^V=d_k/V^{\nu_k^s\cdot\mathbf 1-1},\qquad d_k>0.
$$

Let $x(t)$ be a deterministic trajectory on $[0,T]$, where $T>0$, satisfying

$$
\dot x(t)=\sum_{k=1}^K d_k x(t)^{\nu_k^s}\nu_k,\qquad x(0)=x_0\in\mathbb R_{\ge0}^d.
$$

Here $u^v=\prod_{\ell=1}^d u_\ell^{v_\ell}$, with $0^0=1$. Let $\gamma\ge0$ be a $C^\infty$ function with compact support in $\mathbb R_{>0}^d$, equal to $1$ on $B_r(x(t))$ for every $t\in[0,T]$ and some $r>0$, where $B_r(a)$ is the open ball of radius $r$ about $a$. The cutoff-modified mass-action intensities use the falling-factorial polynomial at real arguments:

$$
\lambda_k^V(q)=\gamma(q/V)c_k^V
\prod_{\ell=1}^d\prod_{i=0}^{\nu_{k\ell}^s-1}(q_\ell-i),
\qquad q\in\mathbb R^d.
$$

An empty product equals $1$. Assume these intensity functions are nonnegative and define their normalized versions by

$$
A_k^V(z)=V^{-1}\lambda_k^V(Vz),\qquad z\in\mathbb R^d.
$$

Let $Y_1,\dots,Y_K$ be independent [unit-rate Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md). For $0<\beta<1$, define

$$
h_V=V^{-\beta},\qquad \eta(s)=h_V\lfloor s/h_V\rfloor.
$$

The normalized exact process $X^V$ and the normalized Euler tau-leap process $Z^V$ are specified on $[0,T]$ by

$$
X^V(t)=X^V(0)+\sum_{k=1}^K\frac{\nu_k}{V}
Y_k\left(V\int_0^t A_k^V(X^V(s)) ds\right),
$$

$$
Z^V(t)=X^V(0)+\sum_{k=1}^K\frac{\nu_k}{V}
Y_k\left(V\int_0^t A_k^V(Z^V(\eta(s))) ds\right).
$$

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Poisson clock construction of bounded lattice jump paths](../../../Probability/markov-chains/density-dependent-markov-chains/poisson-clock-construction-on-the-lattice.md)
- [Jump rates of a Poisson time change](../../../Probability/markov-chains/density-dependent-markov-chains/jump-rates-of-a-poisson-time-change.md)

## Sources

- Assumption (ii) in Section 2.1 prints the exponent in the specialization of $c_k^V$ with the opposite sign, contradicting its own order condition $c_k^V=\mathcal O(V^{1-\nu_k^s\cdot\mathbf 1})$.
- D. F. Anderson, A. Ganguly and T. G. Kurtz, Error analysis of tau-leap simulation methods, Ann. Appl. Probab. 21 (2011), 2226–2262, Sections 2.1–2.2, equations (2.1), (2.5)–(2.7), and Section 3, equations (3.1)–(3.2). <https://doi.org/10.1214/10-AAP756>
