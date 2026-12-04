# Pre-cohesive adjoint string

Let $\mathcal E,\mathcal S$ be cartesian closed extensive categories. A
**pre-cohesive adjoint string** consists of

$$
p_!\dashv p^*\dashv p_*\dashv p^!,
$$

with $p_!,p_*:\mathcal E\to\mathcal S$ and $p^*,p^!:\mathcal S\to\mathcal E$, such
that $p^*$ and $p^!$ are full and faithful, $p_!$ preserves finite products, and the
Nullstellensatz holds (every canonical $\theta_X:p_*X\to p_!X$ is epic).

This is the category-level definition: no equalizers or topos hypothesis is imposed.
When $\mathcal E,\mathcal S$ are toposes and $p^*\dashv p_*$ is geometric, it specializes
to the pre-cohesive geometric-morphism notion. Continuity is not part of pre-cohesion.

## Depends on

- [Adjoint quadruple](../../../adjunctions-and-kan-extensions/adjoint-quadruple.md)
- [Fully faithful functor](../../../categories-and-functors/fully-faithful-functor.md)
- [Finitary extensive category](../../../regular-and-extensive-categories/finitary-extensive-category.md)
- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)
- [Equivalent Nullstellensatz conditions](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/nullstellensatz-conditions.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Definition 2.4 and the opening of §3, explicitly distinguishing category-level
  pre-cohesion from its geometric-morphism specialization.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
