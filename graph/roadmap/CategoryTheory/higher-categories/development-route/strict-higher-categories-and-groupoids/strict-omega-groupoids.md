# Strict omega-groupoids

Let $X$ be a [strict $\omega$-category](strict-omega-categories.md), let $0 \le p < n$ and let $x \in X_n$. A *$p$-inverse* of $x$ is a cell $y \in X_n$ with $s_p(y) = t_p(x)$, $t_p(y) = s_p(x)$,

$$
y \circ_p x = 1^n_{s_p(x)} \qquad \text{and} \qquad x \circ_p y = 1^n_{t_p(x)} .
$$

A *strict $\omega$-groupoid* is a strict $\omega$-category in which every $n$-cell has a $p$-inverse for all $0 \le p < n$. For $m \ge 0$ a *strict $m$-groupoid* is a strict $m$-category with the same property for $0 \le p < n \le m$.

The morphisms between strict $\omega$-groupoids are all [strict functors](strict-omega-functors.md) between the underlying strict $\omega$-categories. A strict $1$-groupoid is a small [groupoid](../../../examples-of-categories/groupoids-and-connected-categories/groupoid.md).

The inverses are strict: the two displayed equations are equalities of $n$-cells, not equivalences given by higher cells.

## Depends on

- [Strict omega-categories and strict n-categories](strict-omega-categories.md)
- [Strict functors of strict omega-categories](strict-omega-functors.md)
- [Groupoid](../../../examples-of-categories/groupoids-and-connected-categories/groupoid.md), for strict $1$-groupoids

## Proof depends on

None.

## Expansion

A good expansion first compares the definition with that of $\infty$-groupoids in Section 1 of the paper of Brown and Higgins, in particular whether inverses are part of the structure there.

## Sources

- R. Brown and P. J. Higgins, *The equivalence of ∞-groupoids and crossed complexes*, Cahiers de Topologie et Géométrie Différentielle Catégoriques 22 (1981), 371–386, Section 1 (not read; unverified).
