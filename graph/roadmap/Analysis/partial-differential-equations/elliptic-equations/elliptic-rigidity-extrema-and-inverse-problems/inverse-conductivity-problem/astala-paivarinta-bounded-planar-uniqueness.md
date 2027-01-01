# Astala–Päivärinta global uniqueness for bounded planar conductivities

In dimension $d = 2$, Calderón's problem has global uniqueness even for rough bounded measurable conductivities $\gamma \in L^\infty(\Omega)$ bounded away from zero, proved without reducing to a Schrödinger equation by passing to a quasiconformal Beltrami equation.

**Theorem (Astala–Päivärinta, 2006).** Let $\Omega \subset \mathbb{R}^2$ be a nonempty bounded simply connected open domain with [Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md) (more generally, Astala–Päivärinta formulate $\Lambda_\gamma$ on $H^1(\Omega)/H_0^1(\Omega)$ for any bounded simply connected planar domain), and let $\gamma_1, \gamma_2 \in L^\infty(\Omega)$ be real-valued conductivities satisfying $0 < c \le \gamma_j(x) \le C < \infty$ a.e. in $\Omega$ ($j = 1, 2$). If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then $\gamma_1 = \gamma_2$ almost everywhere in $\Omega$.

## Expansion

1. Transfer equality of the Dirichlet-to-Neumann maps on the original domain to equality on a containing disk by extending both conductivities by $1$ (§2, p. 271). On the disk, the conductivity-to-Beltrami reduction gives the conjugate and the coefficient bound.
2. Establish the existence and uniqueness of the whole-plane solutions $f_\mu(z,k)=e^{ikz}M_\mu(z,k)$ for every $k\in\mathbb C$, normalized by $M_\mu(z,k)=1+O(1/|z|)$ as $|z|\to\infty$ at fixed $k$ (Theorem 4.2). For $k\ne0$, establish the representation by an exponential of a quasiconformal change of coordinates and the subexponential growth of $M_\mu$ as $|k|\to\infty$ (Lemma 7.1, Theorem 7.2, and (8.11)). At $k=0$ the normalized solution is the constant $1$.
3. Use the recovered Hilbert transforms and the boundary trace criterion to show that the normalization at spatial infinity selects the CGO traces for both $\mu$ and $-\mu$ and that the boundary data determine the corresponding exterior solutions (Proposition 6.1 and §8, (8.18)–(8.19)).
4. Define the scattering coefficient from the exterior Laurent coefficients, show that it is determined by the boundary data, and derive the $\bar\partial_k$ system (Theorem 5.5 and Corollary 6.2). Establish uniqueness of the transport matrix from the exterior data and the large-$|k|$ asymptotics, with $k=0$ serving as a normalization point (Proposition 8.1 and the proof of Theorem 2 in §8). Use the matrix to determine the interior CGO solution and recover $\mu$ and hence the conductivity almost everywhere from its spatial derivatives at a fixed $k\ne0$ by (8.1), rather than by a $k\to0$ limit.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Planar domains with Lipschitz boundary](../regularity-of-domain-boundaries/has-lipschitz-boundary.md)

## Proof depends on


- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [The real-linear Beltrami form of the planar conductivity equation](conductivity-beltrami-reduction.md)
- [Normalized boundary Hilbert transform for a planar conductivity](beltrami-boundary-hilbert-transform.md)
- [The conductivity boundary map determines the Beltrami Hilbert transform](dtn-recovers-beltrami-hilbert-transform.md)
- [Boundary trace criterion for the real-linear Beltrami equation](beltrami-boundary-trace-criterion.md)

## Sources

- K. Astala and L. Päivärinta, [*Calderón's inverse conductivity problem in the plane*](https://doi.org/10.4007/annals.2006.163.265), Ann. of Math. 163(1) (2006), 265–299: Theorem 1.1.
