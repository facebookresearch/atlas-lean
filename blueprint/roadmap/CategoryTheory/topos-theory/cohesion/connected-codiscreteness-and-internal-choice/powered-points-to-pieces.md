# Powered points-to-pieces maps and epi-continuity

Let $p:\mathcal E\to\mathcal S$ be a pre-cohesive geometric morphism of elementary toposes.
For $X\in\mathcal E$ and $A\in\mathcal S$, let

$$
\delta_{X,A}:p_*(X^{p^*A})\xrightarrow{\cong}(p_*X)^A
$$

be the canonical isomorphism, and $\gamma_{X,A}$ the continuity comparison. Then

$$
\theta_X^A\circ\delta_{X,A}
=\gamma_{X,A}\circ\theta_{X^{p^*A}}.
$$

Since $\theta_{X^{p^*A}}$ is epic by the Nullstellensatz, $\gamma_{X,A}$ is epic if and only
if $\theta_X^A$ is epic. Consequently epi-continuity is equivalent to preservation of
epicity of all points-to-pieces maps by all exponentiation functors of the base.
No local-connectedness or SCC hypothesis is required.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Epi-continuity](../pre-cohesion-and-continuity/epi-continuity.md)
- [Exponential comparison](../../../monoidal-categories/cartesian-closed-functors/exponential-comparison.md)
- [Canonical points-to-pieces transformation](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/points-to-pieces-transformation.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Lemmas 9.1–9.2.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
