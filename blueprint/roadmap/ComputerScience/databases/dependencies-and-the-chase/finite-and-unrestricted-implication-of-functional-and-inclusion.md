# Finite implication of functional and inclusion dependencies need not be unrestricted

Take the natural numbers as the value domain. There exist a [relational schema](relational-schema.md) $S$, a finite set $F$ of [functional and inclusion dependencies](dependency.md) on $S$ and a dependency $\sigma$ on $S$ such that $F$ [finitely implies](finitely-implies.md) $\sigma$ but does not [imply](implies.md) it without restriction: every instance with finite relation extents that [satisfies](holds-in-2.md) every member of $F$ satisfies $\sigma$, while some instance satisfies every member of $F$ but not $\sigma$.

## Proof outline

Take one binary relation $R(A,B)$, hypotheses $A\to B$ and $R[A]\subseteq R[B]$, and conclusion $R[B]\subseteq R[A]$. The FD gives a surjection from the occurring $A$-values onto the occurring $B$-values. In a finite instance the inclusion in the other direction forces the two sets to be equal. But $R=\{(n+1,n):n\in\mathbb N\}$ satisfies the hypotheses and has $0$ in its second projection only.

## Depends on

- [Relational schema](relational-schema.md)
- [Functional and inclusion dependencies on a schema](dependency.md)
- [Satisfaction of a schema dependency](holds-in-2.md)
- [Finite implication of dependencies](finitely-implies.md)
- [Unrestricted implication of dependencies](implies.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995. Theorem 9.2.2 and Fig. 9.1(a) give the separating example.
