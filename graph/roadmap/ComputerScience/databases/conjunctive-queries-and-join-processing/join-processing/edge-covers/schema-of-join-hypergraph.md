# The output heading is the vertex set

If a relational expression $Q$ yields a [join hypergraph](join-hypergraph-2.md) $H$ for a database schema, then schema inference on $Q$ with the same schema returns the vertex set of $H$. Thus every output column of the join is a vertex and every vertex is an output column, even if the ambient attribute type also contains other names.

## Sources

- Atserias, Grohe and Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42 (2013), [§2, p. 1741](http://www.cs.bme.hu/~dmarx/papers/atserias-sicomp2013-joins.pdf#page=5). The query output and its hypergraph use the same attributes. The schema-inference identity is proved here.
