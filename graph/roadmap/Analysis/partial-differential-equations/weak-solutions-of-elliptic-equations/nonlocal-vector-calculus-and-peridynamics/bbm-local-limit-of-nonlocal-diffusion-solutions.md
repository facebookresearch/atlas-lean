# Local limit of nonlocal volume-constrained diffusion

Under second-moment-normalized radial kernel rescaling $\gamma_\delta(x, y) = \delta^{-(d+2)}\gamma(|x-y|/\delta)$, the weak solutions $u_\delta \in V_{\delta, c}(\Omega \cup \Omega_{\mathcal{I}})$ of $-\mathcal{L}_\delta u_\delta = f$ converge strongly in $L^2(\Omega)$ as $\delta \to 0^+$ to the weak solution $u_0 \in H^1_0(\Omega)$ of $-\Delta u_0 = f$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with Lipschitz boundary, and let $f \in L^2(\Omega)$. Let $\gamma : [0, \infty) \to [0, \infty)$ be measurable, supported on $[0, 1]$ (and radially nonincreasing if $d = 1$), and normalized by the second-moment condition

$$
\int_{\mathbb{R}^d} |z|^2 \gamma(|z|)\,dz = d.
$$

For each $\delta > 0$, define $\gamma_\delta(x, y) = \delta^{-(d+2)} \gamma(|x - y| / \delta)$ and let $u_\delta \in V_{\delta, c}(\Omega \cup \Omega_{\mathcal{I}})$ be the unique weak solution of the homogeneous Dirichlet volume-constrained problem

$$
B_\delta(u_\delta, v) = \int_\Omega f(x) v(x)\,dx \qquad \text{for all } v \in V_{\delta, c}(\Omega \cup \Omega_{\mathcal{I}}).
$$

Let $u_0 \in H^1_0(\Omega)$ be the unique weak solution of the classical Dirichlet Poisson problem $\int_\Omega \nabla u_0 \cdot \nabla v\,dx = \int_\Omega f v\,dx$ for all $v \in H^1_0(\Omega)$.

**(1) Strong $L^2$ convergence.** Extending each $u_\delta$ by zero outside $\Omega$,

$$
\lim_{\delta \to 0^+} \|u_\delta - u_0\|_{L^2(\Omega)} = 0.
$$

**(2) Energy convergence.** The nonlocal Dirichlet energies converge to the classical Dirichlet energy:

$$
\lim_{\delta \to 0^+} B_\delta(u_\delta, u_\delta) = \int_\Omega |\nabla u_0(x)|^2\,dx.
$$

## Depends on

- [Well-posedness of nonlocal volume-constrained boundary-value problems](nonlocal-volume-constrained-bvp-well-posedness.md)
- [Existence and uniqueness of weak solutions of the Dirichlet problem for Poisson's equation](../exists-unique-weak-solution-poisson.md)
- [Bourgain–Brezis–Mironescu local limit theorem](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/bourgain-brezis-mironescu-limit-theorem.md)

## Proof depends on

- [Well-posedness of nonlocal volume-constrained boundary-value problems](nonlocal-volume-constrained-bvp-well-posedness.md)
- [Existence and uniqueness of weak solutions of the Dirichlet problem for Poisson's equation](../exists-unique-weak-solution-poisson.md)
- [Bourgain–Brezis–Mironescu local limit theorem](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/bourgain-brezis-mironescu-limit-theorem.md)
- [Nonlocal Poincaré–Friedrichs inequality](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/nonlocal-poincare-friedrichs-inequality.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *Analysis and Approximation of Nonlocal Diffusion Problems with Volume Constraints*, SIAM Review 54(4) (2012), 667–696](https://doi.org/10.1137/110833294), Section 4.3, Theorem 4.7.
- [A. C. Ponce, *An estimate in the spirit of Poincaré's inequality*, J. Eur. Math. Soc. 6(1) (2004), 1–15](https://doi.org/10.4171/jems/1), Theorem 1.2.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 2, Section 2.4.
