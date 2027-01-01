# Hypergraph of a full natural join

Given a database schema, a relational expression made
only of named relations and binary natural joins yields the family of headings of its distinct
relation names. Repeated uses of one name count once; different names remain separate even when
their headings agree. Any other operator, including a projection, yields no hypergraph.

## Sources

- Atserias, Grohe and Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42 (2013), [§2, p. 1741](http://www.cs.bme.hu/~dmarx/papers/atserias-sicomp2013-joins.pdf#page=5). The hypergraph attached to a full join. The partial operation is defined here on relational expressions.
