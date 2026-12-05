# Pre-cohesive category

Let $\mathcal E$ and $\mathcal S$ be finitary extensive cartesian closed categories. A
**pre-cohesive** structure on $\mathcal E$ relative to $\mathcal S$ is an adjoint string

$$
p_!\dashv p^*\dashv p_*\dashv p^!,\qquad
p_!,p_*:\mathcal E\to\mathcal S,\quad p^*,p^!:\mathcal S\to\mathcal E,
$$

such that $p^*$ is full and faithful, $p_!$ preserves finite products, and the canonical
transformation $\theta:p_*\to p_!$ is pointwise epic (the Nullstellensatz).

An object $X$ is **connected** if $p_!X\cong1$. A category of cohesion is a pre-cohesive
category whose comparison $p_!(X^{p^*W})\to(p_!X)^W$ is an isomorphism for all
$X\in\mathcal E$, $W\in\mathcal S$ (Continuity). For toposes, a geometric morphism
$p:\mathcal E\to\mathcal S$ is pre-cohesive when $p^*\dashv p_*$ extends to such a string.

## Depends on

- [Finitary extensive category](../../../regular-and-extensive-categories/finitary-extensive-category.md)
- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)
- [Adjoint quadruple](../../../adjunctions-and-kan-extensions/adjoint-quadruple.md)
- [Fully faithful functor](../../../categories-and-functors/fully-faithful-functor.md)
- [Canonical points-to-pieces transformation](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/points-to-pieces-transformation.md)

## Proof depends on

## Sources

- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29
  (2014), 542–568, Definitions 2.1, 2.5 and 2.6, and §3.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
