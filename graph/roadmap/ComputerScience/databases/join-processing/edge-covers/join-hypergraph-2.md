# Hypergraph of a full natural join

Given a database schema, a relational expression made
only of named relations and binary natural joins yields the family of headings of its distinct
relation names. Repeated uses of one name count once; different names remain separate even when
their headings agree. Any other operator, including a projection, yields no hypergraph.

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), 1737–1767, §2, p. 1741 (the hypergraph $H(Q)$ of a join query $Q$).
