# Tensor tomography of arbitrary order on simple surfaces

On every simple smooth Riemannian surface $(M, g)$ of dimension $2$, the geodesic X-ray transform $I_m$ is solenoidally injective for symmetric covariant tensor fields of every order $m \ge 0$, resolving the two-dimensional tensor tomography problem without curvature sign restrictions.

Let $(M, g)$ be a simple smooth Riemannian surface ($\dim M = 2$) with smooth boundary $\partial M$, and let $m \ge 0$ be any integer.

**Theorem (Paternain–Salo–Uhlmann).** The geodesic X-ray transform $I_m$ on $(M, g)$ is $s$-injective for every $m \ge 0$: if $f \in C^\infty(M; S^m T^*M)$ satisfies $I_m f = 0$ on $\partial_+ SM$, then $f = 0$ when $m = 0$, and there exists a unique $p \in C^\infty(M; S^{m-1} T^*M)$ with $p|_{\partial M} = 0$ such that $f = D p$ when $m \ge 1$.

## Expansion

A complete expansion of the Paternain–Salo–Uhlmann (2013) proof on simple surfaces should establish:

- **Vertical Fourier decomposition and Guillemin–Kazhdan operators $\eta_\pm$:** decompose $u \in C^\infty(SM)$ into fiberwise circle harmonics $u = \sum_{k \in \mathbb{Z}} u_k$ with $X = \eta_+ + \eta_-$ mapping degree $k$ to $k \pm 1$ and satisfying the curvature commutator $[\eta_+, \eta_-] = \frac{i}{2} K V$ (where $V$ is the vertical rotation vector field).
- **Pestov energy identity with no-conjugate-points positivity and Beurling transform:** combine the Pestov energy identity for $u|_{\partial SM} = 0$ solving $X u = -\pi_m^* f$ with the index-form positivity $\|X Z\|_{L^2}^2 - (R Z, Z)_{L^2} \ge 0$ (from absence of conjugate points on a simple surface) to prove that the higher-degree Fourier tail of $u$ satisfies the fiberwise holomorphic equation $\eta_- u_k = 0$ (reducing $s$-injectivity to vanishing of fiberwise holomorphic solutions of $X u = -\pi_m^* f$ modulo degree $< m$).
- **Existence of smooth fiberwise holomorphic integrating factors:** construct nonvanishing fiberwise holomorphic solutions of $X w = 0$ with prescribed boundary data using the surjectivity of $I_0^*$ (ellipticity of the normal operator $I_0^* I_0$) on simple surfaces, and multiply $u$ by such integrating factors to force $u_k = 0$ for all $|k| \ge m$.

## Depends on

- [Solenoidal injectivity on simple manifolds for functions and one-forms](s-injectivity-simple-manifolds-functions-and-one-forms.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)

## Proof depends on

- [Solenoidal injectivity on simple manifolds for functions and one-forms](s-injectivity-simple-manifolds-functions-and-one-forms.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Tensor tomography on surfaces*, Invent. Math. 193 (2013), no. 1, 229–247, Theorem 1.1, [DOI: 10.1007/s00222-012-0432-1](https://doi.org/10.1007/s00222-012-0432-1).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Theorem 11.4.1, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
