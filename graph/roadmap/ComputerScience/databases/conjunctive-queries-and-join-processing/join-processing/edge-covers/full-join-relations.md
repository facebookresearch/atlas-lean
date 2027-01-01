# Relation names of a full natural join

A base relation with name $R$ contributes the singleton $\{R\}$. A binary natural join contributes the union of the two sets of names if both operands contribute sets. Expressions with any other operator do not yield a set of names under this convention. In particular, this is a syntactic test for full natural joins, not a test for equivalence to a full join.

## Sources

- Atserias, Grohe and Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42 (2013), [§2, pp. 1741–1742](http://www.cs.bme.hu/~dmarx/papers/atserias-sicomp2013-joins.pdf#page=5). Query schemas and join-only plans; rejection of other operators is a convention of this partial operation.
