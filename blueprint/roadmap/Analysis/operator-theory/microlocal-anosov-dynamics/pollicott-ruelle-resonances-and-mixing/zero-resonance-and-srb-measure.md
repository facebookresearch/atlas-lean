# Zero resonance, ergodicity, and the invariant volume measure

For a smooth volume-preserving Anosov flow on a closed connected manifold $M$, all scalar Pollicott–Ruelle resonances lie in $\{\operatorname{Im}\lambda \le 0\}$, $\lambda = 0$ is a simple resonance with constant resonant state and invariant-measure projector, and for a contact Anosov flow $\lambda = 0$ is the unique real resonance.

Let $M$ be a closed connected smooth manifold, let $\varphi_t = e^{tX}$ be a smooth Anosov flow preserving a smooth positive-density probability measure $\mu$ on $M$ (which is also the unique Sinai–Ruelle–Bowen physical measure of $\varphi_t$), and let $P = -i X$ act on scalar functions $C^\infty(M; \mathbb{C})$.

**Theorem (Leading resonance at zero).**

**Upper half-plane holomorphy.** Because $\varphi_{-t}^*$ is unitary on $L^2(M, \mu)$, the resolvent $R(\lambda) = (P - \lambda)^{-1}$ is holomorphic on $\{\operatorname{Im}\lambda > 0\}$ with $\|R(\lambda)\|_{L^2 \to L^2} \le (\operatorname{Im}\lambda)^{-1}$, so every Pollicott–Ruelle resonance satisfies $\operatorname{Im}\lambda \le 0$.

**Simplicity at $\lambda = 0$.** The point $\lambda = 0$ is a simple resonance (pole order $J(0) = 1$, algebraic multiplicity $m_P(0) = 1$), with resonant state $1$, co-resonant state $\mu$, and rank-one spectral projector

$$
(\Pi_0 f)(x) = \int_M f\,d\mu \qquad (f \in C^\infty(M; \mathbb{C})).
$$

**Absence of nonzero real resonances.** If $\varphi_t$ is additionally topologically mixing (in particular, if $\varphi_t$ is a contact Anosov flow), then $P$ has no other resonances on the real axis $\mathbb{R} \setminus \{0\}$.

## Depends on

- [Pollicott–Ruelle resonant states and wavefront sets](pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows](../anosov-and-contact-flows/anosov-ergodicity-and-transitivity-of-contact-flows.md)

## Proof depends on

- [Pollicott–Ruelle resonant states and wavefront sets](pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows](../anosov-and-contact-flows/anosov-ergodicity-and-transitivity-of-contact-flows.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, §1.3, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Ruelle zeta function at zero for surfaces*, Invent. Math. 210 (2017), no. 1, 211–229, Lemma 2.2, [DOI: 10.1007/s00222-017-0727-3](https://doi.org/10.1007/s00222-017-0727-3).
- M. Tsujii, *Quasi-compactness of transfer operators for contact Anosov flows*, Nonlinearity 23 (2010), no. 7, 1495–1545, [DOI: 10.1088/0951-7715/23/7/001](https://doi.org/10.1088/0951-7715/23/7/001).
