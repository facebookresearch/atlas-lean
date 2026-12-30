# Strong 2-consistency implies arc consistency, but not conversely

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md) and let $\mathrm{dom}$ give each variable a finite domain. Assume that every domain is nonempty and that $\mathrm{dom}$ is [node consistent](node-consistent.md) for $P$. Call $P$ *arc consistent* within $\mathrm{dom}$ when every listed arc is [consistent](../ac-3-algorithm/arc-consistent.md).

1. If $P$ is [strongly $2$-consistent](strongly-kconsistent.md) within $\mathrm{dom}$, then $P$ is arc consistent within $\mathrm{dom}$.
2. The converse fails in general. Let $x \ne y$ be the only variables, both with domain $\{0, 1\}$; list no self-arcs, and let the constraints on $(x, x)$ and $(y, y)$ allow all pairs of values.
   - Let $(x, y)$ be the only listed arc. Let it allow exactly the pairs $x = 0, y = 0$ and $x = 1, y = 0$, and let the constraint on $(y, x)$ allow the same two pairs. Then $P$ is [symmetric](../ac-3-algorithm/symmetric.md) and arc consistent within $\mathrm{dom}$, but it is not $2$-consistent, since the assignment $y = 1$ does not extend to $x$.
   - Let $(x, y)$ and $(y, x)$ both be listed. Let $(x, y)$ allow exactly the pairs with equal values, and $(y, x)$ exactly the pairs with different values. Then the reverse of every listed arc is listed and $P$ is arc consistent within $\mathrm{dom}$, but it is not $2$-consistent, since the assignment $x = 0$ does not extend to $y$.

When $P$ is symmetric and the reverse of every listed arc is listed, the converse of item 1 does hold: this is the Lean theorem `Cslib.Algorithms.Lean.ArcConsistency.arcConsistent_iff_stronglyKConsistent_two` of the module `CSLibExt.Algorithms.Lean.CSP.StrongConsistency`. By item 2, neither of its two hypotheses can be dropped.

## Depends on

- [Binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
- [Arc consistency](../ac-3-algorithm/arc-consistent.md)
- [Symmetric binary CSP](../ac-3-algorithm/symmetric.md)
- [Node consistency](node-consistent.md)
- [Strong k-consistency of a binary CSP](strongly-kconsistent.md)

## Proof depends on

- [k-consistency](kconsistent.md)
- [Partial solution](is-partial-solution.md)

## Expansion

A good expansion separates item 1, which extends one assigned variable along a listed arc, from the two networks of item 2, and states both with the definitions of the Lean theorem named above. The survey to compare with is V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992), 32–44, p. 36 (not read; unverified).

## Sources

- Items 1 and 2 and their proofs are derived here.
