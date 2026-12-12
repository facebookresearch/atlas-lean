# Henderson Uniqueness Theorem for Pair Potentials

At fixed particle number, volume and temperature, two pairwise additive interaction potentials that produce the same pair correlation function differ by at most an additive constant, so the pair structure determines the pair potential.

Let $\nu\ge1$, let $\Lambda=(\mathbb R/\ell\mathbb Z)^\nu$ be a flat torus of volume $|\Lambda|=\ell^\nu$, let $N\ge2$ and $\beta>0$. For a bounded measurable even function $u:\Lambda\to\mathbb R$, $u(-x)=u(x)$, let $U_u(r_1,\dots,r_N)=\sum_{1\le i<j\le N}u(r_i-r_j)$ and let $\mathbb E_u$ be expectation under the canonical configurational density $Z_u^{-1}e^{-\beta U_u}$ on $\Lambda^N$. The pair correlation function $g_u\in L^\infty(\Lambda)$ is defined by

$$
\mathbb E_u\Big[\sum_{i\ne j}\varphi(r_i-r_j)\Big]=\frac{N(N-1)}{|\Lambda|}\int_\Lambda g_u(x)\varphi(x)dx\quad\text{for all bounded measurable }\varphi .
$$

If $u,u'$ are two such potentials with $g_u=g_{u'}$ almost everywhere on $\Lambda$, then $u-u'$ is almost everywhere equal to a constant.

## Context

Henderson's theorem is the theoretical basis of structure-based coarse-graining methods, such as iterative Boltzmann inversion and inverse Monte Carlo, which fit effective pair potentials to reproduce measured or simulated radial distribution functions. It guarantees that such an inverse problem has at most one solution up to a constant shift.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $w=u'-u$ and $F_u=-\beta^{-1}\log Z_u$. The Gibbs-Bogoliubov inequality, which is Jensen's inequality for the exponential, gives $F_{u'}\le F_u+\mathbb E_u[U_{u'}-U_u]$ and $F_u\le F_{u'}+\mathbb E_{u'}[U_u-U_{u'}]$, with equality in either only if $U_{u'}-U_u$ is almost everywhere constant. Both expectations equal $\tfrac{N(N-1)}{2|\Lambda|}\int_\Lambda g(x)w(x)dx$ for the common $g$, so adding the inequalities forces equality, and hence $\sum_{i<j}w(r_i-r_j)=c$ for almost every configuration. By Fubini, for almost every $(r_1,\dots,r_{N-1})$ the function $r_N\mapsto\sum_{j<N}w(r_N-r_j)$ is almost everywhere constant, so for every nonzero wave vector $k$ the Fourier coefficient satisfies $\hat w(k)\sum_{j<N}e^{-ik\cdot r_j}=0$; the trigonometric sum vanishes only on a null set, so $\hat w(k)=0$ for all $k\ne0$ and $w$ is constant. Prerequisites: the Gibbs-Bogoliubov inequality with its equality case, Fourier series on the torus, and the fact that the zero set of a nonzero real-analytic function has measure zero.

## Sources

- R. L. Henderson, A uniqueness theorem for fluid pair correlation functions, Phys. Lett. A 49 (1974) 197-198. [doi:10.1016/0375-9601(74)90847-0](https://doi.org/10.1016/0375-9601%2874%2990847-0)
- J. T. Chayes, L. Chayes, On the validity of the inverse conjecture in classical density functional theory, J. Stat. Phys. 36 (1984) 471-488. [doi:10.1007/BF01010992](https://doi.org/10.1007/BF01010992)
