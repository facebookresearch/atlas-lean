# Superadditive capillary-wave dispersion admits exact resonant triads

Pure deep-water capillary waves satisfy the superadditive dispersion relation $\omega(k) = \sqrt{\sigma/\rho}\,|k|^{3/2}$, which is of decay type on $\mathbb{R}^2 \setminus \{0\}$ and admits exact three-wave resonant triads for every wavenumber scale.

**Theorem.** Let $\sigma > 0$ be surface tension, $\rho > 0$ be fluid density, and $\omega(k) = \sqrt{\sigma/\rho}\,|k|^{3/2}$ for $k \in \mathbb{R}^2 \setminus \{0\}$. More generally, let $\omega(k) = c|k|^\alpha$ with $c > 0$ and $\alpha > 1$ on $\mathbb{R}^d \setminus \{0\}$ ($d \ge 2$). Then:

1. **Nonempty resonant triad manifold:** For every $r_1, r_2 > 0$, there exists a unique angle $\theta \in (0, \pi)$ between $k_1$ and $k_2$ with $|k_1| = r_1$, $|k_2| = r_2$ such that $k_3 = k_1 + k_2$ is nonzero and satisfies $\omega(k_1) + \omega(k_2) = \omega(k_3)$, because $f(\theta) := (r_1^2 + r_2^2 + 2 r_1 r_2 \cos\theta)^{\alpha/2}$ decreases continuously from $(r_1 + r_2)^\alpha > r_1^\alpha + r_2^\alpha$ at $\theta = 0$ to $|r_1 - r_2|^\alpha < r_1^\alpha + r_2^\alpha$ at $\theta = \pi$.
2. **Exact symmetric capillary triad:** For $\alpha = 3/2$ and equal wavenumbers $|k_1| = |k_2| = r > 0$, the exact resonant opening angle is

$$
\theta_* = 2 \arccos\left(2^{-1/3}\right) \in (0, \pi), \qquad \cos\theta_* = 2^{1/3} - 1,
$$

yielding $|k_3| = |k_1 + k_2| = 2 r \cos(\theta_*/2) = 2^{2/3} r$ and $|k_1|^{3/2} + |k_2|^{3/2} = 2 r^{3/2} = (2^{2/3} r)^{3/2} = |k_3|^{3/2}$.

## Remarks

This decay-type behavior contrasts directly with subadditive deep-water surface gravity waves ($\alpha = 1/2 < 1$), where three-wave resonances are forbidden.

## Depends on

- [Three-wave and four-wave resonant manifolds](three-wave-and-four-wave-resonant-manifolds.md)

## Proof depends on

- [Three-wave and four-wave resonant manifolds](three-wave-and-four-wave-resonant-manifolds.md)

## Sources

- V. E. Zakharov and N. N. Filonenko, *Weak turbulence of capillary waves*, J. Appl. Mech. Tech. Phys. 8(5) (1967), 37–40, [DOI:10.1007/bf00915178](https://doi.org/10.1007/bf00915178).
- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 1.3.1, pp. 31–34, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
