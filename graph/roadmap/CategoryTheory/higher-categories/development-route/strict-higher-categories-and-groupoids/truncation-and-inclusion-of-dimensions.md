# Truncation and inclusion of dimensions for strict higher categories

Let $m \ge 0$.

- For a [strict $\omega$-category](strict-omega-categories.md) $X$ let $\tau_m X$ be the strict $m$-category of its cells of dimensions $0, \dots, m$ with their sources, targets, identities and compositions; the cells of dimension above $m$ are forgotten. On a [strict functor](strict-omega-functors.md) $\tau_m$ is restriction to these cells.
- For a strict $m$-category $C$ let $\iota_m C$ be the globular set with $(\iota_m C)_n = C_n$ for $n \le m$ and $(\iota_m C)_n = C_m$ for $n > m$, where every source, target and identity map between dimensions $\ge m$ is the identity map of the set $C_m$. For $p < m \le n$ the composition $\circ_p$ of $n$-cells is that of $C_m$, and for $m \le p < n$ it is $x \circ_p x = x$, the only case in which two $n$-cells are composable.

Then:

1. $\iota_m C$ is a strict $\omega$-category, $\iota_m$ is a functor on strict functors, and $\tau_m \iota_m C = C$.
2. For every strict $m$-category $C$ and every strict $\omega$-category $X$, applying $\tau_m$ is a bijection from the strict functors $\iota_m C \to X$ to the strict functors $C \to \tau_m X$, natural in $C$ and $X$. So $\iota_m$ is left adjoint to $\tau_m$, and $\iota_m$ is fully faithful.
3. A strict $\omega$-category $X$ is isomorphic to $\iota_m C$ for some strict $m$-category $C$ if and only if every cell of $X$ of dimension above $m$ is an identity cell $1_x$. In that case the canonical strict functor $\iota_m \tau_m X \to X$ is an isomorphism.

Truncation in this sense forgets cells; it is not the quotient of the $m$-cells by the relation of being connected by an $(m+1)$-cell.

## Depends on

- [Strict omega-categories and strict n-categories](strict-omega-categories.md)
- [Strict functors of strict omega-categories](strict-omega-functors.md)
- [Functor](../../../categories-and-functors/functor.md), for $\tau_m$ and $\iota_m$
- [Adjunction between functors](../../../adjunctions-and-kan-extensions/adjunction.md), for item 2
- [Fully faithful structure on a functor: definition](../../../categories-and-functors/isomorphisms-equivalences-and-transport/fully-faithful-structure-on-a-functor/statement.md), for item 2

## Proof depends on

- [Globular sets](globular-sets.md), for the iterated sources and targets of an identity cell
- [Strict omega-categories and strict n-categories](strict-omega-categories.md), for the unit law and the interchange with identities, in items 1 and 2
- [Adjunction between functors](../../../adjunctions-and-kan-extensions/adjunction.md), for the adjunction given by the natural bijections of item 2

## Expansion

A good expansion first finds in Section 1.4 of Leinster's book the inclusions between dimensions and compares them with the ones above, then treats separately the axioms for $\iota_m C$, the unique extension of a strict functor along $\iota_m$, and the recognition of the strict $\omega$-categories with only identity cells above dimension $m$.

## Sources

- T. Leinster, *Higher Operads, Higher Categories*, Cambridge University Press, 2004, Section 1.4, Definition 1.4.8 and Proposition 1.4.12 (not read; unverified), for strict higher categories in each dimension.

The main result is derived here.
