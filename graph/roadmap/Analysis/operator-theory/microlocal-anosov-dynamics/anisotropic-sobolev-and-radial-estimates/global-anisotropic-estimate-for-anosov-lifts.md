# Global microlocal propagation estimate along Anosov bicharacteristics

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian bundle with smooth flow lift $\varphi_{-t}^*$ and generator $\mathbf{P} = -i \mathcal{L}_X$, and let $H^{sG}(M; \mathcal{E})$ ($G = G_m$) be a Faure–Sjöstrand anisotropic Sobolev space with graph domain $\mathcal{D}_{sG}$.

Use a smooth positive density for the $L^2$ pairing and the formal adjoint $\mathbf P^*$. The order $m$ takes values in $[-1,1]$, equals $1$ near the stable conormal directions and $-1$ near the unstable ones, and satisfies $H_p m\le 0$ for $p(x,\xi)=\xi(X(x))$. The domain $\mathcal D_{sG}$ consists of the $u\in H^{sG}$ with $\mathbf Pu\in H^{sG}$. The norm $H^{-N}$ is the ordinary Sobolev norm of order $-N$ on bundle sections.

**Planned global anisotropic a priori estimate.** For every $C_0 > 0$, the target is a threshold $s_*(C_0, G) > 0$ such that for all $s > s_*(C_0, G)$, every compact set $K \subset \{\lambda \in \mathbb{C} : \operatorname{Im}\lambda > -C_0\}$, and every $N > s$, there exists $C > 0$ such that for all $\lambda \in K$ and all $u \in \mathcal{D}_{sG}$,

$$
\|u\|_{H^{sG}} \le C \|(\mathbf{P} - \lambda) u\|_{H^{sG}} + C \|u\|_{H^{-N}}.
$$

The target includes the analogous bound for the formal $L^2$-adjoint $\mathbf{P}^* - \bar{\lambda}$ on $H^{-sG}(M; \mathcal{E})$ with the roles of $E_s^*$ and $E_u^*$ reversed. Its domain is $\{v\in H^{-sG}:\mathbf P^*v\in H^{-sG}\}$. On an empty base or a bundle of rank zero both inequalities are $0\le 0$.

**Planned prerequisites for the absorption argument.** On a nonempty base with positive bundle rank, take $\mathbf X=\mathcal L_X$, $\mu=-i\lambda$ and order $sm$ in the [absorbed family](semiclassical-absorption-for-anosov-lifts.md). The following inputs remain to be supplied:

- A radial sink estimate for the absorbed lift with loss $h^{-1}$ uniform for $\lambda\in K$ and small $h$.
- Bounds for the absorbed lift and its adjoint on their respective maximal graph domains, not just on smooth sections.
- A comparison at fixed $h$ between the exponential norms and the elliptic variable-order norms on bundle sections, for both signs of the order. Comparing different values of $h$ within the exponential construction does not address this requirement.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Existence of a Faure–Sjöstrand escape function on the cotangent bundle](anosov-escape-function-on-cotangent-bundle.md)
- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)

## Proof depends on

- [Transport thresholds for Anosov lifts](transport-thresholds-for-anosov-lifts.md)
- [Semiclassical absorption for Anosov lifts](semiclassical-absorption-for-anosov-lifts.md)
- [Anisotropic estimate away from the radial sink](anisotropic-estimate-away-from-the-radial-sink.md)
- [Smoothing remainder for removal of Anosov absorption](anosov-absorption-remainder.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), (3.15), §4.1 after (4.1) (dependence on $h$ within the exponential construction), §4.2, Lemmas 4.1 and 4.5, (4.12)–(4.13) and (4.26), and §4.3, (4.39)–(4.40) (absorbed bundle estimates in the exponential spaces).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290), [arXiv:1306.4203v4](https://arxiv.org/abs/1306.4203v4), §3.1 and §3.3, Proposition 3.4 and (3.10) (semiclassical form with absorption on differential forms).
- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z), [arXiv:1003.0513v1](https://arxiv.org/abs/1003.0513v1), §4.1, (45)–(47), and §4.3.1, (49)–(50) (variable-order realization and conjugation for the scalar generator) (not read; unverified).
