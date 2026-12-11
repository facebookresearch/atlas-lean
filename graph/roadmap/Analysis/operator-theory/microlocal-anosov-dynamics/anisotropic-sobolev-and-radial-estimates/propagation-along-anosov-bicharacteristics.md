# Global microlocal propagation estimate along Anosov bicharacteristics

Combining elliptic regularity away from $p^{-1}(0)$, the radial source estimate at $E_s^*$, propagation of singularities along $H_p$ from $E_s^*$ to $E_u^*$, and the radial sink estimate at $E_u^*$ yields a global coercive Fredholm a priori estimate for $\mathbf{P} - \lambda$ on $H^{sG}(M; \mathcal{E})$.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian bundle with smooth flow lift $\varphi_{-t}^*$ and generator $\mathbf{P} = -i \mathcal{L}_X$, and let $H^{sG}(M; \mathcal{E})$ ($G = G_m$) be a Faure–Sjöstrand anisotropic Sobolev space with graph domain $\mathcal{D}_{sG}$.

**Lemma (Global anisotropic a priori estimate).** For every $C_0 > 0$, there exists $s_*(C_0, G) > 0$ such that for all $s > s_*(C_0, G)$, every compact set $K \subset \{\lambda \in \mathbb{C} : \operatorname{Im}\lambda > -C_0\}$, and every $N > s$, there exists $C > 0$ such that for all $\lambda \in K$ and all $u \in \mathcal{D}_{sG}$,

$$
\|u\|_{H^{sG}} \le C \|(\mathbf{P} - \lambda) u\|_{H^{sG}} + C \|u\|_{H^{-N}}.
$$

The analogous estimate holds for the formal $L^2$-adjoint $\mathbf{P}^* - \bar{\lambda}$ on the dual space $H^{-sG}(M; \mathcal{E})$ with the roles of $E_s^*$ and $E_u^*$ reversed.

## Expansion

A complete expansion of the global anisotropic a priori estimate should assemble four microlocal regimes via a pseudodifferential partition of unity on $S^*M$:

- **Elliptic region ($S^*M \setminus \kappa(\Sigma_p)$):** apply microlocal elliptic regularity for $\mathbf{P} - \lambda$ outside the characteristic set.
- **Radial source ($U_s$):** apply the radial source estimate at $S^*E_s^*$ using $s > s_0(\mathbf{P}, -C_0)$.
- **Intermediate bicharacteristics ($\kappa(\Sigma_p) \setminus (U_s \cup U_u)$):** apply Hörmander real-principal-type propagation of singularities along $H_p$ (with $H_p m \le -c_0 < 0$) from $U_s$ into a punctured shell around $S^*E_u^*$.
- **Radial sink ($U_u$):** apply the radial sink estimate at $S^*E_u^*$ using $-s < s_0'(\mathbf{P}, -C_0)$, and patch with variable-order commutators.

## Depends on

- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)
- [Microlocal radial source estimate at the stable conormal bundle](microlocal-radial-source-estimate.md)
- [Microlocal radial sink estimate at the unstable conormal bundle](microlocal-radial-sink-estimate.md)

## Proof depends on

- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)
- [Microlocal radial source estimate at the stable conormal bundle](microlocal-radial-source-estimate.md)
- [Microlocal radial sink estimate at the unstable conormal bundle](microlocal-radial-sink-estimate.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §3.1 and Proposition 3.2, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, §3.2–3.3, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
