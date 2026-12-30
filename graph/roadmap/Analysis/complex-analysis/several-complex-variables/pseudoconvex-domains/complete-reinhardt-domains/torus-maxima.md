# Torus maxima of continuous plurisubharmonic functions

Let $n\ge 1$ and let $U\subseteq\mathbb C^n$ be a Reinhardt domain, not necessarily complete. Write $T=\{\lambda\in\mathbb C^n:|\lambda_j|=1\text{ for all }j\}$ and $\lambda z=(\lambda_j z_j)_{j=1}^n$.

For a continuous plurisubharmonic function $u:U\to\mathbb R$, the orbit maximum

$$
M(z)=\max_{\lambda\in T}u(\lambda z)
$$

is continuous and plurisubharmonic on $U$, and $M(\lambda z)=M(z)$ for every $\lambda\in T$. If $u$ is an exhaustion, so is $M$: for every real $c$, the closure of $\{z\in U:M(z)<c\}$ in $\mathbb C^n$ is compact and contained in $U$.

## Depends on

- [Complete Reinhardt domain](complete-reinhardt-domain.md): the Reinhardt condition of invariance under coordinate rotations.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): continuity and the complex-line submean inequality.
- [Hartogs pseudoconvexity by a continuous exhaustion](hartogs-pseudoconvexity.md): relative compactness of strict sublevels.

## Proof depends on

- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md): compactness of $T$.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): attainment of the orbit maximum.
- [Generalized tube lemma](../../../../../Topology/compactness/generalized-tube-lemma.md): product neighbourhoods of compact fibres.
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): comparison of angular means.
- [A closed subset of a compact space is compact](../../../../../Topology/compactness/closed-subset-compact.md)

## Expansion

- Continuity of the maximum of a jointly continuous function over a fixed nonempty compact parameter space.

## Sources

- The orbit maximum theorem is derived here. For the Reinhardt, complex-line and exhaustion conventions only: [Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.5 (2026, §1.2, p. 25; §2.4, Definition 2.4.8, pp. 83–84; §2.5, Definition 2.5.3, p. 92)][lebl2026scv] (not read; unverified).

[lebl2026scv]: https://www.jirka.org/scv/scv.pdf
