# Solenoidal injectivity of all orders on Anosov surfaces

On every closed oriented smooth Riemannian surface $(M, g)$ whose geodesic flow is Anosov — without any restriction on the sign of the Gaussian curvature — the closed-geodesic X-ray transform $I_m$ is solenoidally injective for symmetric tensors of every order $m \ge 0$.

Let $(M, g)$ be a closed oriented smooth Riemannian surface ($\dim M = 2$) whose unit geodesic flow on $SM$ is Anosov (regions of positive Gaussian curvature may occur, while Klingenberg's theorem guarantees absence of conjugate points).

**Theorem (Paternain–Salo–Uhlmann, Guillarmou).** For every integer $m \ge 0$, the closed-geodesic X-ray transform $I_m$ on $(M, g)$ is $s$-injective: if $f \in C^\infty(M; S^m T^*M)$ integrates to zero over every closed geodesic of $(M, g)$, then $f \equiv 0$ for $m = 0$, and $f = D p$ for some $p \in C^\infty(M; S^{m-1} T^*M)$ for $m \ge 1$.

## Expansion

A complete expansion of $s$-injectivity on general Anosov surfaces should establish:

- **Absence of conjugate points for Anosov geodesic flows (Klingenberg 1974):** prove that an Anosov geodesic flow on a closed manifold has no conjugate points, yielding nonnegativity of the Pestov index form $\|X Z\|^2 - (R Z, Z) \ge 0$ without $K \le 0$.
- **Fiberwise holomorphic invariant distributions (Paternain–Salo–Uhlmann 2014):** prove that for $m = 0, 1$, $s$-injectivity follows from the Pestov identity and smooth Livšic, and that for $m \ge 2$, $s$-injectivity reduces to the existence of fiberwise holomorphic invariant distributions with prescribed positive Fourier modes.
- **Microlocal regularity of invariant distributions via the $0$-resolvent (Guillarmou 2017):** use the anisotropic Sobolev resolvent $R(0)$ to construct fiberwise holomorphic invariant distributions and prove $s$-injectivity for all $m \ge 2$ on every Anosov surface.

## Depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Pollicott–Ruelle resonant states and wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)

## Proof depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Pollicott–Ruelle resonant states and wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Spectral rigidity and invariant distributions on Anosov surfaces*, J. Differential Geom. 98 (2014), no. 1, 147–181, Theorem 1.1, [DOI: 10.4310/jdg/1406137697](https://doi.org/10.4310/jdg/1406137697).
- C. Guillarmou, *Invariant distributions and X-ray transform for Anosov flows*, J. Differential Geom. 105 (2017), no. 2, 177–208, Theorem 1.1, [DOI: 10.4310/jdg/1486522813](https://doi.org/10.4310/jdg/1486522813).
- W. Klingenberg, *Riemannian manifolds with geodesic flow of Anosov type*, Ann. of Math. (2) 99 (1974), 1–13, [DOI: 10.2307/1971011](https://doi.org/10.2307/1971011).
