# Failure of meromorphic resolvent continuation on the flat two-torus

On the flat $2$-torus $S\mathbb{T}^2 = \mathbb{T}^2 \times S^1$, the resolvent $(-i X - \lambda)^{-1}$ paired against any nonzero base Fourier mode $e^{i k \cdot x}$ equals $-(\lambda^2 - |k|^2)^{-1/2}$, which has square-root branch points at $\lambda = \pm |k|$ and therefore admits no single-valued meromorphic continuation to any neighborhood of $\pm |k|$ and no Fredholm resolvent framework there.

Let $P = -i X = -i(\cos\theta\,\partial_{x_1} + \sin\theta\,\partial_{x_2})$ be the geodesic flow generator on $S\mathbb{T}^2 = \mathbb{T}^2 \times S^1$ with normalized Liouville measure $\mu$. For $\operatorname{Im}\lambda > 0$, the forward resolvent $R(\lambda) = (P - \lambda)^{-1} = i \int_0^\infty e^{i\lambda t} \varphi_{-t}^*\,dt$ is bounded on $L^2(S\mathbb{T}^2, \mu)$.

**Theorem (Hypothesis-removal check: branch-point obstruction to meromorphic resolvent).** For every nonzero lattice vector $k \in \mathbb{Z}^2 \setminus \{0\}$ and every $\lambda \in \mathbb{C}$ with $\operatorname{Im}\lambda > 0$, the smooth observable $e_k(x, \theta) = e^{i k \cdot x}$ satisfies

$$
\bigl\langle R(\lambda) e_k,\, e_k \bigr\rangle_{L^2(S\mathbb{T}^2)} = \frac{1}{2\pi} \int_0^{2\pi} \frac{d\theta}{|k| \cos\theta - \lambda} = -\frac{1}{\sqrt{\lambda^2 - |k|^2}},
$$

where the holomorphic branch on $\{\operatorname{Im}\lambda > 0\}$ satisfies $\sqrt{\lambda^2 - |k|^2} \sim \lambda$ as $\operatorname{Im}\lambda \to +\infty$. Consequently:

**Algebraic branch points.** Although $\lambda \mapsto -(\lambda^2 - |k|^2)^{-1/2}$ continues analytically across the open segment $(-|k|, |k|)$ onto a two-sheeted Riemann surface, the points $\lambda = \pm |k|$ are square-root branch points around which analytic continuation changes sign. Hence $\lambda \mapsto \langle R(\lambda) e_k, e_k \rangle$ admits **no single-valued meromorphic continuation** to any open neighborhood of $\lambda = |k|$ or $\lambda = -|k|$ (and thus $R(\lambda) : C^\infty(S\mathbb{T}^2) \to \mathcal{D}'(S\mathbb{T}^2)$ admits no meromorphic continuation to any horizontal strip $\{\operatorname{Im}\lambda > -\gamma\}$ with $\gamma > 0$, nor to any open set containing $\pm |k|$ for any $k \in \mathbb{Z}^2 \setminus \{0\}$).

**Failure of anisotropic Fredholm continuation.** There exists no Hilbert space $\mathcal{H}$ with continuous inclusions $C^\infty(S\mathbb{T}^2) \hookrightarrow \mathcal{H} \hookrightarrow \mathcal{D}'(S\mathbb{T}^2)$ on which $P - \lambda$ is a holomorphic index-$0$ Fredholm family across any open connected neighborhood intersecting $\{\operatorname{Im}\lambda > 0\}$ and containing $\lambda = \pm |k|$ for any $k \in \mathbb{Z}^2 \setminus \{0\}$.

## Depends on

- [The geodesic flow on the flat two-torus is not Anosov](flat-torus-geodesic-flow-is-not-anosov.md)
- [Meromorphic continuation of the Anosov resolvent](../pollicott-ruelle-resonances-and-mixing/analytic-fredholm-meromorphic-resolvent.md)

## Proof depends on

- [The geodesic flow on the flat two-torus is not Anosov](flat-torus-geodesic-flow-is-not-anosov.md)
- [Failure of exponential mixing on the flat two-torus](flat-torus-failure-of-exponential-mixing.md)
- [Meromorphic continuation of the Anosov resolvent](../pollicott-ruelle-resonances-and-mixing/analytic-fredholm-meromorphic-resolvent.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, §1.1, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, AMS, 2019, §1.1, [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
