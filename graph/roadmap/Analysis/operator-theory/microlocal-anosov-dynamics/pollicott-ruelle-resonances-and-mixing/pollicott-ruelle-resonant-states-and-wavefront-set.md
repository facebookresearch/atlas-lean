# Pollicott–Ruelle resonant states and wavefront sets

At every Pollicott–Ruelle resonance $\lambda_0 \in \operatorname{Res}(\mathbf{P})$, the finite-rank spectral projector $\Pi_{\lambda_0}$ maps $C^\infty(M; \mathcal{E})$ onto the finite-dimensional space of generalized resonant states, every element of which has Hörmander wavefront set contained in the unstable conormal bundle $E_u^*$.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with bundle lift generator $\mathbf{P} = -i \mathcal{L}_X$ on $\mathcal{E} \to M$, and let $\lambda_0 \in \operatorname{Res}(\mathbf{P})$ be a pole of the meromorphic resolvent $R(\lambda) = (\mathbf{P} - \lambda)^{-1}$.

**Theorem (Laurent expansion and wavefront localization).** Near $\lambda_0$, the resolvent admits the Laurent expansion

$$
R(\lambda) = R_H(\lambda) - \sum_{j=1}^{J(\lambda_0)} \frac{(\mathbf{P} - \lambda_0)^{j-1} \Pi_{\lambda_0}}{(\lambda - \lambda_0)^j},
$$

where $R_H(\lambda) : C^\infty(M; \mathcal{E}) \to \mathcal{D}'(M; \mathcal{E})$ is holomorphic near $\lambda_0$, $J(\lambda_0) \ge 1$ is the pole order, and the finite-rank **spectral projector**

$$
\Pi_{\lambda_0} := -\frac{1}{2\pi i} \oint_{\gamma_{\lambda_0}} R(\lambda)\,d\lambda
$$

(integrated counterclockwise along a small circle around $\lambda_0$ containing no other resonance) satisfies $\Pi_{\lambda_0}^2 = \Pi_{\lambda_0}$, $\mathbf{P} \Pi_{\lambda_0} = \Pi_{\lambda_0} \mathbf{P}$, and $(\mathbf{P} - \lambda_0)^{J(\lambda_0)} \Pi_{\lambda_0} = 0$. Its range is the finite-dimensional space of **generalized resonant states**

$$
\operatorname{ran}(\Pi_{\lambda_0}) = \bigl\{u \in \mathcal{D}'(M; \mathcal{E}) : \mathrm{WF}(u) \subseteq E_u^* \text{ and } (\mathbf{P} - \lambda_0)^{J(\lambda_0)} u = 0\bigr\},
$$

whose dimension $m_{\mathbf{P}}(\lambda_0) := \operatorname{rank}(\Pi_{\lambda_0})$ is the **algebraic multiplicity** of $\lambda_0$. Dually, the range of the formal adjoint $\Pi_{\lambda_0}^*$ consists of **generalized co-resonant states** $v \in \mathcal{D}'(M; \mathcal{E})$ satisfying $\mathrm{WF}(v) \subseteq E_s^*$ and $(\mathbf{P}^* - \bar{\lambda}_0)^{J(\lambda_0)} v = 0$.

## Depends on

- [Meromorphic continuation of the Anosov resolvent](analytic-fredholm-meromorphic-resolvent.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Hörmander topology on distributions with prescribed wavefront cone](../../../distributions/wavefront-sets/hormander-topology-on-distributions-with-wavefront-bound.md)

## Proof depends on

- [Meromorphic continuation of the Anosov resolvent](analytic-fredholm-meromorphic-resolvent.md)
- [Independence of Pollicott–Ruelle resonances from the escape function](../anisotropic-sobolev-and-radial-estimates/independence-of-resonances-from-escape-function.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](../anisotropic-sobolev-and-radial-estimates/dual-anisotropic-sobolev-pairing.md)
- [Hörmander topology on distributions with prescribed wavefront cone](../../../distributions/wavefront-sets/hormander-topology-on-distributions-with-wavefront-bound.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §3.2 and Proposition 3.3, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Theorem 1.5, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
