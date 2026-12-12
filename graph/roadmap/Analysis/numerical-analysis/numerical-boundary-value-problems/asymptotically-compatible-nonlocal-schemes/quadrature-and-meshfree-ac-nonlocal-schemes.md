# Asymptotically compatible quadrature and meshfree nonlocal schemes

Quadrature-based finite-difference and meshfree discretizations of nonlocal diffusion achieve asymptotic compatibility when their weights reproduce polynomials on each interaction ball $B_\delta(x_i)$, giving uniform $O(\delta)$ local consistency under quadratic reproduction and $O(\delta^2)$ under cubic reproduction.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded domain, let $\{x_i\}_{i=1}^N \subset \widehat{\Omega}$ be a quasi-uniform point cloud with fill distance $h > 0$, and consider a radial nonlocal diffusion operator

$$
\mathcal{L}_\delta u(x) = 2 \int_{B_\delta(x)} \bigl(u(y) - u(x)\bigr)\,\gamma_\delta(|y - x|)\,dy, \qquad \int_{\mathbb{R}^d} z_\alpha z_\beta \gamma_\delta(|z|)\,dz = \delta_{\alpha\beta}.
$$

Approximate $\mathcal{L}_\delta u(x_i)$ by a quadrature stencil

$$
\mathcal{L}_{\delta, h} u(x_i) = \sum_{j : |x_j - x_i| \le \delta} \omega_{i,j} \bigl(u(x_j) - u(x_i)\bigr).
$$

Write $z_{i,j} = x_j - x_i$ and suppose that for every interior node $x_i \in \Omega$:

**(1) Nonnegativity and uniform $\ell^\infty$ stability.** The weights satisfy $\omega_{i,j} \ge 0$ with sufficient stencil connectivity so that $-\mathcal{L}_{\delta, h}$ obeys a uniform discrete maximum principle and stability bound $\|(-\mathcal{L}_{\delta, h})^{-1}\|_{\ell^\infty} \le C$ independent of $(h, \delta)$.

**(2) Polynomial-reproducing moment conditions.** The weights reproduce the exact continuum moments up to degree $2$ (quadratic reproduction): for all $1 \le \alpha, \beta \le d$,

$$
\sum_{j : |z_{i,j}| \le \delta} \omega_{i,j} (z_{i,j})_\alpha = 0, \qquad \sum_{j : |z_{i,j}| \le \delta} \omega_{i,j} (z_{i,j})_\alpha (z_{i,j})_\beta = 2 \,\delta_{\alpha\beta},
$$

with bounded higher-moment sum $\sum_j \omega_{i,j} |z_{i,j}|^3 \le C \delta$ (obtained, for instance, via Trask–You–Yu–Parks optimization-based GMLS quadrature weights whenever $\delta / h \ge r_{\min}$ ensures polynomial unisolvence on $B_\delta(x_i)$).

Then for every smooth solution $u_0 \in C^4(\overline{\widehat{\Omega}})$ of $-\Delta u_0 = f$ with exact collar data $u_h = u_0$ on $\Omega_{\mathcal{I}}$:

**(a) Quadratic reproduction.** Under condition (2), the truncation error obeys $\|\mathcal{L}_{\delta, h} u_0 - \Delta u_0\|_\infty = O(\delta)$ uniformly in $h$.

**(b) Cubic reproduction.** If in addition the weights satisfy vanishing third moments,

$$
\sum_{j : |z_{i,j}| \le \delta} \omega_{i,j} (z_{i,j})_\alpha (z_{i,j})_\beta (z_{i,j})_\gamma = 0 \qquad (1 \le \alpha, \beta, \gamma \le d),
$$

with $\sum_j \omega_{i,j} |z_{i,j}|^4 \le C \delta^2$, then the truncation error improves to $\|\mathcal{L}_{\delta, h} u_0 - \Delta u_0\|_\infty = O(\delta^2)$ uniformly in $h$.

In either case, the discrete solutions converge in $\ell^\infty$ to $u_0$ along every refinement path $(h, \delta) \to (0, 0)$ obeying the unisolvence ratio $\delta / h \ge r_{\min}$.

## Depends on

- [Asymptotic compatibility of nonlocal discretizations](asymptotic-compatibility-of-nonlocal-schemes.md)
- [Consistency and stability imply convergence](../consistency-and-stability-imply-convergence.md)

## Proof depends on

- [Asymptotic compatibility of nonlocal discretizations](asymptotic-compatibility-of-nonlocal-schemes.md)
- [Consistency and stability imply convergence](../consistency-and-stability-imply-convergence.md)

## Sources

- [N. Trask, H. You, Y. Yu and M. L. Parks, *An asymptotically compatible meshfree quadrature rule for nonlocal problems with applications to peridynamics*, Comput. Methods Appl. Mech. Engrg. 343 (2019), 151–165](https://doi.org/10.1016/j.cma.2018.08.016), Sections 2–3 and Theorem 2.1.
- [X. Tian and Q. Du, *Analysis and Comparison of Different Approximations to Nonlocal Diffusion and Linear Peridynamic Equations*, SIAM J. Numer. Anal. 51(6) (2013), 3458–3482](https://doi.org/10.1137/13091631x), Section 3.2.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes for Robust Discretization of Parametrized Problems with Applications to Nonlocal Models*, SIAM Review 62(1) (2020), 199–227](https://doi.org/10.1137/19m1296720), Section 4.
