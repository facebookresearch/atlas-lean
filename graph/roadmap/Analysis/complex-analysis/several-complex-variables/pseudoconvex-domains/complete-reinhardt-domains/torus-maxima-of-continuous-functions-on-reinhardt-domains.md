# Torus maxima of continuous functions on Reinhardt domains

Let $n\ge 1$ and let $U\subseteq\mathbb C^n$ be a Reinhardt domain, not necessarily complete. Thus $U$ is nonempty, open, connected and invariant under coordinate rotations. Write

$$
T=\{\lambda\in\mathbb C^n:|\lambda_j|=1\text{ for all }j\},\qquad
\lambda z=(\lambda_j z_j)_{j=1}^n.
$$

For every continuous $u:U\to\mathbb R$, the maximum

$$
M(z)=\max_{\lambda\in T}u(\lambda z)
$$

is attained at each $z\in U$. The function $M$ is continuous on $U$ and satisfies $M(\mu z)=M(z)$ for all $\mu\in T$. If $u$ is an exhaustion, so is $M$. Here an exhaustion is a function whose strict sublevel sets have compact closure in $\mathbb C^n$ contained in $U$.

## Depends on

- [Complete Reinhardt domain](complete-reinhardt-domain.md): only invariance under coordinate rotations is required.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Hartogs pseudoconvexity by a continuous exhaustion](hartogs-pseudoconvexity.md): the exhaustion condition alone.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): attainment of the maximum (`IsCompact.exists_isMaxOn`).
- [Berge's maximum theorem: continuity of the value function](../../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-continuous-value.md): the fixed compact set case (`IsCompact.continuous_sSup`).
- [A closed subset of a compact space is compact](../../../../../Topology/compactness/closed-subset-compact.md)

## Sources

- The orbit maximum result for continuous functions is derived here. For the Reinhardt and exhaustion conventions only: [Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.5 (2026, §1.2, p. 25; §2.5, Definition 2.5.3, p. 92)][lebl2026scv] (not read; unverified).

[lebl2026scv]: https://www.jirka.org/scv/scv.pdf
