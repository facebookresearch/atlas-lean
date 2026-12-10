# The output heading is the vertex set

If a relational expression $Q$ yields a [join hypergraph](join-hypergraph-2.md) $H$ for a database schema, then schema inference on $Q$ with the same schema returns the vertex set of $H$. Thus every output column of the join is a vertex and every vertex is an output column, even if the ambient attribute type also contains other names.

## Sources

- Derived here. In A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), 1737–1767, §2, p. 1741, the answer of a join query $Q$ is an $A_Q$-relation, and $A_Q$ is the vertex set of $H(Q)$.
