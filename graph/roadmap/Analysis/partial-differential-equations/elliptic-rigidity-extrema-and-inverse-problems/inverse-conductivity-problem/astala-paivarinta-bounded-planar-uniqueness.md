# Astala–Päivärinta global uniqueness for bounded planar conductivities

In dimension $d = 2$, Calderón's problem has global uniqueness even for rough bounded measurable conductivities $\gamma \in L^\infty(\Omega)$ bounded away from zero, proved without reducing to a Schrödinger equation by passing to a quasiconformal Beltrami equation.

**Theorem (Astala–Päivärinta, 2006).** Let $\Omega \subset \mathbb{R}^2$ be a nonempty bounded simply connected open domain with [Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md) (more generally, Astala–Päivärinta formulate $\Lambda_\gamma$ on $H^1(\Omega)/H_0^1(\Omega)$ for any bounded simply connected planar domain), and let $\gamma_1, \gamma_2 \in L^\infty(\Omega)$ be real-valued conductivities satisfying $0 < c \le \gamma_j(x) \le C < \infty$ a.e. in $\Omega$ ($j = 1, 2$). If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then $\gamma_1 = \gamma_2$ almost everywhere in $\Omega$.

## Expansion

Break this theorem into four sub-results: (1) reduction of $\nabla \cdot (\gamma \nabla u) = 0$ and its $\gamma$-harmonic conjugate $v$ to the $\mathbb{R}$-linear Beltrami equation $\bar\partial f = \mu \overline{\partial f}$ with Beltrami coefficient $\mu = (1 - \gamma)/(1 + \gamma)$ satisfying $\|\mu\|_{L^\infty} < 1$; (2) existence and uniqueness of subexponentially growing quasiconformal CGO solutions $f_\mu(z, k) = e^{i k z} M_\mu(z, k)$ for all $k \in \mathbb{C}$; (3) recovery of the boundary Hilbert transform $\mathcal{H}_\gamma$ and the trace $f_\mu|_{\partial\Omega}$ directly from $\Lambda_\gamma$; and (4) transport of the $\bar\partial_k$ scattering data and the $k \to 0$ limit recovering $\mu$ and hence $\gamma$ a.e.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Planar domains with Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md)

## Proof depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)

## Sources

- K. Astala and L. Päivärinta, [*Calderón's inverse conductivity problem in the plane*](https://doi.org/10.4007/annals.2006.163.265), Ann. of Math. 163(1) (2006), 265–299: Theorem 1.1.
