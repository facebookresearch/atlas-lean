# Solenoidal injectivity on closed manifolds of nonpositive curvature

On any closed smooth Riemannian manifold $(M, g)$ of dimension $n \ge 2$ with Anosov geodesic flow and nonpositive sectional curvature $K \le 0$ (in particular, any closed negatively curved manifold), the closed-geodesic X-ray transform $I_m$ is solenoidally injective for symmetric tensors of every order $m \ge 0$.

Let $(M, g)$ be a closed smooth Riemannian manifold of dimension $n \ge 2$ with nonpositive sectional curvature $K \le 0$ everywhere and Anosov unit geodesic flow (for example, any closed manifold with strictly negative sectional curvature $K < 0$).

**Theorem (Croke–Sharafutdinov, Paternain–Salo–Uhlmann).** For every integer $m \ge 0$, the closed-geodesic X-ray transform $I_m$ on $(M, g)$ is $s$-injective: if $f \in C^\infty(M; S^m T^*M)$ integrates to zero along every closed geodesic of $(M, g)$, then $f \equiv 0$ when $m = 0$, and there exists $p \in C^\infty(M; S^{m-1} T^*M)$ such that $f = D p$ when $m \ge 1$.

## Expansion

A complete expansion of this theorem should establish:

- **Smooth Livšic reduction:** use transitivity of the contact Anosov geodesic flow and the smooth Livšic theorem to produce $u \in C^\infty(SM)$ solving $X u = \pi_m^* f$.
- **Fiberwise spherical-harmonic decomposition $X = X_+ + X_-$:** decompose $u = \sum_{k=0}^\infty u_k$ into fiberwise spherical harmonics of degree $k$ on $S_x M$ with $X_\pm : \Omega_k \to \Omega_{k \pm 1}$.
- **Localized Pestov identity in degree $k$ (Paternain–Salo–Uhlmann 2015, Proposition 3.5):** apply the localized Pestov energy identity for $X_\pm$ on each spherical harmonic $u_k$ ($k \ge m$) together with nonpositivity of the curvature term $-(R Z, Z)_{L^2} \ge 0$ (from $K \le 0$) to prove $u_k = 0$ for all $k \ge m$, concluding $u = \pi_{m-1}^* p$ and $f = D p$.

## Depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)

## Proof depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows](../anosov-and-contact-flows/anosov-ergodicity-and-transitivity-of-contact-flows.md)

## Sources

- C. B. Croke and V. A. Sharafutdinov, *Spectral rigidity of a compact negatively curved manifold*, Topology 37 (1998), no. 6, 1265–1273, Theorem 1.3, [DOI: 10.1016/S0040-9383(97)00086-4](https://doi.org/10.1016/S0040-9383(97)00086-4).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Invariant distributions, Beurling transforms and tensor tomography in higher dimensions*, Math. Ann. 363 (2015), no. 1–2, 305–362, Theorem 1.1 and Proposition 3.5, [DOI: 10.1007/s00208-015-1169-0](https://doi.org/10.1007/s00208-015-1169-0).
