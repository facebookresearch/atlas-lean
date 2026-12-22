# Asymptotic compatibility of conforming piecewise-linear finite elements

Continuous piecewise-linear ($P_1$) and higher-order ($P_k$, $k \ge 1$) conforming Lagrange finite-element Galerkin discretizations of nonlocal volume-constrained diffusion are unconditionally asymptotically compatible as $(h, \delta) \to (0, 0)$ along every refinement path.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded polyhedral open domain, and let $\gamma_\delta(x, y) = \delta^{-(d+2)}\gamma(|x - y| / \delta)$ be a radial nonnegative kernel supported on $[0, 1]$ (radially nonincreasing if $d = 1$) with second moment $\int_{\mathbb{R}^d} |z|^2 \gamma(|z|)\,dz = d$. Let $\{\mathcal{T}_h\}_{h > 0}$ be a shape-regular family of simplicial triangulations of $\Omega$ of mesh size $h \to 0$, and let $V_h^k \subset H^1_0(\Omega)$ ($k \ge 1$) denote the continuous piecewise-polynomial Lagrange finite-element space of degree $k$ extended by zero on $\Omega_{\mathcal{I}}$ (generalizing the 1D space of [P1 finite elements](../../finite-element-methods/finite-element-method-in-one-dimension/p1-space.md)).

Because $V_h^k \subset H^1_0(\Omega) \subset V_{\delta, c}(\widehat{\Omega})$ for every $\delta > 0$, each $V_h^k$ is conforming for both the nonlocal problem and the classical Dirichlet Poisson problem, and standard $H^1$ nodal interpolation satisfies

$$
|w - I_h w|_{V_\delta(\widehat{\Omega})} \le C \,\|\nabla(w - I_h w)\|_{L^2(\Omega)} \to 0 \qquad (h \to 0^+)
$$

uniformly in $\delta \in (0, \delta_0]$ for every $w \in C_c^\infty(\Omega)$. Consequently, for every $f \in L^2(\Omega)$ and every sequence $(\delta_n, h_n) \to (0, 0)$, the conforming Galerkin solutions $u_{\delta_n, h_n} \in V_{h_n}^k$ satisfy

$$
\lim_{n \to \infty} \|u_{\delta_n, h_n} - u_0\|_{L^2(\Omega)} = 0,
$$

where $u_0 \in H^1_0(\Omega)$ solves $-\Delta u_0 = f$.

## Depends on

- [Tian–Du abstract Galerkin theorem for asymptotic compatibility](tian-du-abstract-ac-galerkin-theorem.md)
- [Sobolev space $H^1_0(U)$](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Tian–Du abstract Galerkin theorem for asymptotic compatibility](tian-du-abstract-ac-galerkin-theorem.md)
- [Bourgain–Brezis–Mironescu local limit theorem](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/nonlocal-and-fractional-sobolev-spaces/bourgain-brezis-mironescu-limit-theorem.md)

## Sources

- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 4, Theorem 4.1.
- [X. Tian and Q. Du, *Analysis and Comparison of Different Approximations to Nonlocal Diffusion and Linear Peridynamic Equations*, SIAM J. Numer. Anal. 51(6) (2013), 3458–3482](https://doi.org/10.1137/13091631x), Section 4.2.
