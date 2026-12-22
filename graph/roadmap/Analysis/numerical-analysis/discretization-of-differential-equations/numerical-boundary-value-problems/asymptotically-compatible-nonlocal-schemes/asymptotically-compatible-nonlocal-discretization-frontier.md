# Adaptive and nonlinear peridynamic asymptotic compatibility frontier

Tian and Du prove asymptotic compatibility for conforming Galerkin finite-element spaces containing continuous piecewise-linear functions for linear nonlocal diffusion and linear state-based peridynamics on general meshes in any dimension; extensions to meshfree, quadrature, discontinuous Galerkin, spectral, and nonlinear nonlocal models remain active research.

Let $d \in \{2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain, and consider a family of nonlocal variational or peridynamic problems $P_\delta$ with horizon $\delta > 0$ and local limit $P_0$ (linearized Navier elasticity or Griffith brittle fracture). Under shape-regular unstructured triangulations $\mathcal{T}_h$ (or quasi-uniform point clouds) of mesh size $h \to 0$:

**(1) Nonlocal discrete compactness (Stummel framework).** For nonconforming or quadrature-perturbed discretizations $u_{\delta, h}$, asymptotic compatibility follows once the discrete operators satisfy uniform stability, discrete Kolmogorov–Riesz precompactness as $(h, \delta) \to (0, 0)$, and weak-strong consistency of the discrete energy functionals against the local limit energy.

**(2) Linearized peridynamics and nonlinear fracture frontier.** For linearized state-based peridynamics, continuous $P_1$ finite-element Galerkin discretizations inherit asymptotic compatibility to classical Navier–Cauchy elasticity (Tian–Du 2014, 2020), whereas capturing sharp crack discontinuities in nonlinear cohesive peridynamics requires discontinuous or enriched spaces paired with asymptotically compatible quadrature rules and discrete $\Gamma$-convergence estimates.

## Depends on

- [Asymptotic compatibility of conforming piecewise-linear finite elements](conforming-p1-fem-asymptotic-compatibility.md)
- [Asymptotically compatible quadrature and meshfree nonlocal schemes](quadrature-and-meshfree-ac-nonlocal-schemes.md)
- [Local Navier-elasticity limit and brittle fracture energy in peridynamics](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/peridynamic-navier-limit-and-fracture-energy.md)

## Proof depends on

- [Asymptotic compatibility of conforming piecewise-linear finite elements](conforming-p1-fem-asymptotic-compatibility.md)
- [Asymptotically compatible quadrature and meshfree nonlocal schemes](quadrature-and-meshfree-ac-nonlocal-schemes.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Stummel discrete compactness and uniform-in-$(\delta, h)$ discrete nonlocal Poincaré–Korn inequalities on unstructured meshes (Tian–Du 2014, Section 3.2; Tian–Du 2020, Section 3).
2. Asymptotically compatible discontinuous Galerkin (DG) and interior-penalty schemes for nonlocal diffusion and linear peridynamics (Tian–Du 2020, Section 4).
3. Quadrature-error analysis for exact versus approximate intersection of horizon balls $B_\delta(x)$ with simplicial mesh elements in $d = 2, 3$.
4. Discrete $\Gamma$-convergence of finite-element and meshfree approximations to cohesive/brittle peridynamic fracture models.

## Sources

- [X. Tian and Q. Du, *Asymptotically Compatible Schemes for Robust Discretization of Parametrized Problems with Applications to Nonlocal Models*, SIAM Review 62(1) (2020), 199–227](https://doi.org/10.1137/19m1296720), Abstract, Sections 3, 4, 5, and 6.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 3.2.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapters 5 and 6.
