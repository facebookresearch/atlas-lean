# Inverses in strict omega-categories

Let $X$ be a [strict $\omega$-category](strict-omega-categories.md). For $0 \le p < n$, a [$p$-inverse](strict-omega-groupoids.md) of an $n$-cell is taken with respect to the composition $\circ_p$.

1. **Uniqueness.** An $n$-cell $x$ has at most one $p$-inverse.
2. **Boundaries.** Let $y$ be the $p$-inverse of $x \in X_n$. If $p = n - 1$, then $s(y) = t(x)$ and $t(y) = s(x)$. If $p < n - 1$, then $s(y)$ is the $p$-inverse of $s(x)$ and $t(y)$ is the $p$-inverse of $t(x)$.
3. **Reduction to codimension one.** If for every $n \ge 1$ every $n$-cell of $X$ has an $(n-1)$-inverse, then $X$ is a strict $\omega$-groupoid.
4. **Functors.** A strict functor sends the $p$-inverse of a cell to the $p$-inverse of its image. Hence being a strict $\omega$-groupoid is a property of a strict $\omega$-category, and the forgetful functor from strict $\omega$-groupoids to strict $\omega$-categories is fully faithful.
5. **Dimensions.** For $m \ge 0$, the [truncation](truncation-and-inclusion-of-dimensions.md) $\tau_m X$ of a strict $\omega$-groupoid $X$ is a strict $m$-groupoid, and the inclusion $\iota_m C$ of a strict $m$-groupoid $C$ is a strict $\omega$-groupoid.

## Depends on

- [Strict omega-categories and strict n-categories](strict-omega-categories.md)
- [Strict functors of strict omega-categories](strict-omega-functors.md)
- [Strict omega-groupoids](strict-omega-groupoids.md)
- [Truncation and inclusion of dimensions for strict higher categories](truncation-and-inclusion-of-dimensions.md)
- [Fully faithful structure on a functor: definition](../../../categories-and-functors/isomorphisms-equivalences-and-transport/fully-faithful-structure-on-a-functor/statement.md), for item 4

## Proof depends on

- [Globular sets](globular-sets.md), for the iterated sources and targets of the source and the target of a cell
- [Category](../../../categories-and-functors/category.md), for the category of $n$-cells under $\circ_p$ with the $p$-cells as objects
- [Groupoid](../../../examples-of-categories/groupoids-and-connected-categories/groupoid.md), for item 3, where this category is shown to be a groupoid
- [Strict omega-categories and strict n-categories](strict-omega-categories.md), for the interchange laws, in item 3
- [Truncation and inclusion of dimensions for strict higher categories](truncation-and-inclusion-of-dimensions.md), its item 1, for item 5

## Expansion

A good expansion first compares the statement with Section 1 of the paper of Brown and Higgins, then gives a page for the category whose morphisms are the $n$-cells of $X$ under $\circ_p$ and whose objects are its $p$-cells, in which $p$-inverses are inverse morphisms, and separates the reduction to codimension one, which needs the interchange law, from the other items, which do not.

## Sources

- R. Brown and P. J. Higgins, *The equivalence of ∞-groupoids and crossed complexes*, Cahiers de Topologie et Géométrie Différentielle Catégoriques 22 (1981), 371–386, Section 1 (not read; unverified), for strict ∞-groupoids.

The main result is derived here.
