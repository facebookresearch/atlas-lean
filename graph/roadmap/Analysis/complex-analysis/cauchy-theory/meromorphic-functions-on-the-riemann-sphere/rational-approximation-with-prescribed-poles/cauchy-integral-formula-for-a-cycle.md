# Cauchy integral formula for a cycle

Let $\Gamma$ be a [cycle](../../isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md) in an open set $U\subseteq\mathbb C$ that is homologous to zero in $U$, and let $f$ be [holomorphic](../../cauchy-riemann-equations/holomorphic-function.md) on $U$. Then every point $z$ of $U$ off the trace of $\Gamma$ satisfies

$$n(\Gamma;z)f(z)=\frac1{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta,$$

where $n(\Gamma;z)$ is the winding number of $\Gamma$ about $z$, and the integral over $\Gamma$ is the integer combination of its path integrals.

## Depends on

- [Winding number and null homology for a planar cycle](../../isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md)
- [First derivative of a Cauchy-type integral](../../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md)
- [Winding numbers vanish near infinity](../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md)
- [An entire function of sublinear growth is constant](../../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md)

## Expansion

Write $g(\zeta,z)=\frac{f(\zeta)-f(z)}{\zeta-z}$ for $\zeta\ne z$ and $g(z,z)=f'(z)$, on $U\times U$.

- Prove that $z\mapsto\int_\Gamma g(\zeta,z)\,d\zeta$ is holomorphic on $U$ (stated without proof in Lebl, 2026, §4.2, proof of Theorem 4.2.2 and Exercise 4.2.1, p. 97).
- Prove that $z\mapsto\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta$ is holomorphic on $\mathbb C\setminus\Gamma$ (Lebl, 2026, §4.2, proof of Theorem 4.2.2, p. 97, with Corollary 3.4.2).
- Prove that if $z\in U\setminus\Gamma$ and $n(\Gamma;z)=0$, then $\int_\Gamma g(\zeta,z)\,d\zeta=\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta$ (Lebl, 2026, §4.2, proof of Theorem 4.2.2, p. 97).
- Prove that the set of $z\in\mathbb C\setminus\Gamma$ with $n(\Gamma;z)=0$ is open and contains the unbounded component of $\mathbb C\setminus\Gamma$ (Lebl, 2026, §4.2, proof of Theorem 4.2.2, p. 97, with Proposition 4.1.3).
- Prove that if $|f|\le M$ on the paths of $\Gamma$ and $\ell$ is the total length of $\Gamma$, then $\left|\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta\right|\le\frac{M\ell}{d(z,\Gamma)}$ for every $z\notin\Gamma$ (Lebl, 2026, §4.2, proof of Theorem 4.2.2, p. 97).
- Prove that an entire function $h$ with $h(z)\to0$ as $|z|\to\infty$ is identically zero (Lebl, 2026, §4.2, proof of Theorem 4.2.2, pp. 97–98, with Theorem 3.3.10).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=97), version 1.10 (November 5, 2026), §4.2, Theorem 4.2.2, pp. 97–98.
- Version read: J. Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026), PDF SHA-256 e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1.
