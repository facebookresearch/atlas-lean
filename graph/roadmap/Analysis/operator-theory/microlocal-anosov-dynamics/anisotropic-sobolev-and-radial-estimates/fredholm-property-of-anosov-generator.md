# Fredholm property of the Anosov generator on anisotropic Sobolev spaces

For any smooth Anosov flow on a closed manifold $M$ and any $C_0 > 0$, choosing $s > s_*(C_0, G)$ makes $\mathbf{P} - \lambda : \mathcal{D}_{sG} \to H^{sG}(M; \mathcal{E})$ a holomorphic index-$0$ Fredholm family on $\{\operatorname{Im}\lambda > -C_0\}$, invertible for $\operatorname{Im}\lambda \gg 1$, with meromorphic inverse having finite-rank poles.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian vector bundle with smooth flow lift $\varphi_{-t}^* : C^\infty(M; \mathcal{E}) \to C^\infty(M; \mathcal{E})$ covering $\varphi_t$, and let $\mathbf{P} = -i \mathcal{L}_X$ be its infinitesimal generator ($\varphi_{-t}^* = e^{-i t \mathbf{P}}$).

**Theorem (Faure–Sjöstrand, Dyatlov–Zworski).** For every $C_0 > 0$, there exists $s_*(C_0, G) > 0$ such that for every $s > s_*(C_0, G)$:

- **Holomorphic Fredholm family:** $\mathbf{P} - \lambda : \mathcal{D}_{sG} \to H^{sG}(M; \mathcal{E})$ is a holomorphic family of Fredholm operators of index $0$ on the half-plane $\Omega_{C_0} = \{\lambda \in \mathbb{C} : \operatorname{Im}\lambda > -C_0\}$.
- **Invertibility in a high upper half-plane:** There exists $C_1 = C_1(s, G) > 0$ such that for all $\lambda \in \mathbb{C}$ with $\operatorname{Im}\lambda > C_1$, $\mathbf{P} - \lambda : \mathcal{D}_{sG} \to H^{sG}(M; \mathcal{E})$ is invertible, and its inverse agrees on $C^\infty(M; \mathcal{E})$ with the convergent forward Laplace transform

$$
R(\lambda) f = (\mathbf{P} - \lambda)^{-1} f = i \int_0^\infty e^{i \lambda t} \varphi_{-t}^* f\,dt \qquad (\operatorname{Im}\lambda > C_1).
$$

- **Meromorphic resolvent on $\Omega_{C_0}$:** $(\mathbf{P} - \lambda)^{-1} : H^{sG}(M; \mathcal{E}) \to \mathcal{D}_{sG}$ extends from $\{\operatorname{Im}\lambda > C_1\}$ to a meromorphic family of bounded operators on $\Omega_{C_0}$ whose poles are discrete with finite-rank Laurent principal parts.

## Expansion

For the pullback on differential forms, the absorbed inverse supplies an invertible comparison operator: at fixed semiclassical scale the absorber is smoothing, so removing it is a compact perturbation and preserves the Fredholm index. The forward Laplace identity gives high-half-plane injectivity in an ordinary negative-order Sobolev space; index zero then yields surjectivity. For a general smooth bundle lift, supply the corresponding propagation and adjoint estimates and the high-half-plane inverse, and complete the index-zero and analytic Fredholm arguments on the fixed graph domain.

## Depends on

- [Global microlocal propagation estimate along Anosov bicharacteristics](propagation-along-anosov-bicharacteristics.md)
- [Atkinson's compact-parametrix characterization](../../compact-and-fredholm/atkinson-compact-parametrix.md)

## Proof depends on

- [Global microlocal propagation estimate along Anosov bicharacteristics](propagation-along-anosov-bicharacteristics.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)
- [Atkinson's compact-parametrix characterization](../../compact-and-fredholm/atkinson-compact-parametrix.md)
- [Fredholm index is constant on preconnected families](../../compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-preconnected.md)
- [Invertibility of the semiclassically absorbed Anosov generator](invertibility-of-semiclassically-absorbed-anosov-generator.md)
- [High-half-plane injectivity of the Anosov generator](high-half-plane-injectivity-of-anosov-generator.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Theorem 1.4, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Propositions 3.1 and 3.2, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
