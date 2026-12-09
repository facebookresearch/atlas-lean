# Independence of Pollicott–Ruelle resonances from the escape function

On any half-plane $\{\operatorname{Im}\lambda > -C_0\}$, the poles, Laurent principal parts, and generalized resonant states of the resolvent $(\mathbf{P} - \lambda)^{-1} : C^\infty(M; \mathcal{E}) \to \mathcal{D}'(M; \mathcal{E})$ are independent of the choice of admissible escape function $G$ and regularity parameter $s > s_*(C_0, G)$.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with smooth bundle lift $\varphi_{-t}^*$ on $\mathcal{E} \to M$ and generator $\mathbf{P} = -i \mathcal{L}_X$. Fix $C_0 > 0$, and let $(s_1, G_1)$ and $(s_2, G_2)$ be any two admissible pairs (Faure–Sjöstrand escape functions and scales $s_j > s_*(C_0, G_j)$) for which $\mathbf{P} - \lambda : \mathcal{D}_{s_j G_j} \to H^{s_j G_j}(M; \mathcal{E})$ is Fredholm of index $0$ with meromorphic inverse on $\Omega_{C_0} = \{\operatorname{Im}\lambda > -C_0\}$.

**Theorem (Intrinsic nature of the resonance spectrum).**

- **Agreement of meromorphic resolvents:** The meromorphic operator families $R_1(\lambda), R_2(\lambda) : C^\infty(M; \mathcal{E}) \to \mathcal{D}'(M; \mathcal{E})$ obtained by restricting the inverses of $\mathbf{P} - \lambda$ on $H^{s_1 G_1}$ and $H^{s_2 G_2}$ agree identically on $\Omega_{C_0}$ (having the same poles and identical finite-rank Laurent principal parts).
- **Intrinsic wavefront characterization of generalized resonant states:** For every $\lambda_0 \in \Omega_{C_0}$ and every integer $k \ge 1$, the spaces of generalized resonant states coincide and admit the intrinsic wavefront characterization

$$
\ker_{H^{s_1 G_1}}\bigl((\mathbf{P} - \lambda_0)^k\bigr) = \ker_{H^{s_2 G_2}}\bigl((\mathbf{P} - \lambda_0)^k\bigr) = \bigl\{u \in \mathcal{D}'_{E_u^*}(M; \mathcal{E}) : (\mathbf{P} - \lambda_0)^k u = 0\bigr\}.
$$

## Depends on

- [Fredholm property of the Anosov generator on anisotropic Sobolev spaces](fredholm-property-of-anosov-generator.md)
- [Hörmander topology on distributions with prescribed wavefront cone](../../../distributions/wavefront-sets/hormander-topology-on-distributions-with-wavefront-bound.md)

## Proof depends on

- [Fredholm property of the Anosov generator on anisotropic Sobolev spaces](fredholm-property-of-anosov-generator.md)
- [Microlocal radial source estimate at the stable conormal bundle](microlocal-radial-source-estimate.md)
- [Microlocal radial sink estimate at the unstable conormal bundle](microlocal-radial-sink-estimate.md)
- [Global microlocal propagation estimate along Anosov bicharacteristics](propagation-along-anosov-bicharacteristics.md)
- [Hörmander topology on distributions with prescribed wavefront cone](../../../distributions/wavefront-sets/hormander-topology-on-distributions-with-wavefront-bound.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Theorem 1.5, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §3.2 and Proposition 3.3, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
