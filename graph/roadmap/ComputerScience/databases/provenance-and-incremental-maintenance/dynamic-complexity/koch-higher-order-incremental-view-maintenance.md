# Koch: higher-order incremental view maintenance in a ring of databases

Generalized multiset relations over partial records form a ring of databases in which aggregate queries are polynomials whose deltas under single-tuple updates have strictly lower degree, so that every materialized aggregate value can be refreshed with a constant amount of work.

**Theorem (Koch, 2010).** A *generalized multiset relation* (GMR) is a function $R$ from finite partial records (finite maps from attribute names to values, of arbitrary schema) to $\mathbb Z$ with finite support. With pointwise addition and with the product $(R \cdot S)(r) = \sum_{r_1 \cup r_2 = r,\ r_1, r_2 \text{ consistent}} R(r_1) \cdot S(r_2)$ (natural join of consistent records), GMRs form a commutative ring, the *ring of databases*, whose unit is the GMR mapping the empty record to $1$; joins of relations over different schemas such as $R(A) \cdot S(B)$ are products within this single ring. The aggregation calculus AGCA expresses aggregate queries as polynomials in relation atoms, constants and condition atoms over this ring; the *degree* of a query is the maximal number of relation atoms in a monomial of its polynomial normal form (degree $0$ for queries without relation atoms). For a single-tuple update $u$, inserting or deleting one tuple of one relation, define $\Delta_u q$ by $q(D + u) = q(D) + \Delta_u q(D)$. For every AGCA query $q$ without nested aggregates, of degree $k$:

1. for every single-tuple update $u$, $\Delta_u q$ is an AGCA query of degree at most $k - 1$ whose parameters are the values of the update tuple; iterating over arbitrary sequences of updates $u_1, \dots, u_k$, the mixed $k$-th delta $\Delta_{u_k} \cdots \Delta_{u_1} q$ depends only on the update tuples and not on the database, and every delta of order $k + 1$ is $0$;
2. consequently, when $q$ and all its higher-order deltas are materialized as views keyed by the group-by values of $q$ and the parameters of the updates, each individual aggregate value stored in these views is refreshed under a single-tuple update with a constant number of additions and multiplications, independent of the database. The number of stored values that change can be large (inserting $R(a)$ changes every group of $R(A) \cdot S(B)$ grouped by $A, B$ with $A = a$), and the views may require space polynomial in the database.

## Expansion

The ring structure gives a normal form of AGCA queries as sums of monomials, and deltas satisfy $\Delta(q_1 + q_2) = \Delta q_1 + \Delta q_2$ and $\Delta(q_1 q_2) = \Delta q_1 \cdot q_2 + q_1 \cdot \Delta q_2 + \Delta q_1 \cdot \Delta q_2$; the delta of a relation atom under a single-tuple update is a condition on the update parameters containing no relation atom, so every monomial of the delta has fewer relation atoms, which gives item 1 by induction. For item 2, the view for $\Delta^{(i)} q$ is refreshed by adding the value of $\Delta^{(i+1)} q$ at the current update parameters, which is itself a materialized value; no join with the database is evaluated, so each refreshed entry costs a constant number of arithmetic operations. Unit-cost arithmetic on integers is assumed, and the cost per update is constant per refreshed entry, not for the whole result.

Key unstated prerequisites needed before this node is ready for formalization:

- Generalized multiset relations over partial records and the ring of databases.
- The aggregation calculus AGCA, its polynomial normal form and degrees.
- Delta rules for sums and products and the hierarchy of materialized higher-order delta views.

## Depends on

- [Z-relations and delta rules for incremental maintenance](../z-relations-and-delta-rules-for-incremental-maintenance.md)
- [Grouping and aggregation semantics](../../bags-and-nulls/grouping-and-aggregation-semantics.md)

## Proof depends on

- [Z-relations and delta rules for incremental maintenance](../z-relations-and-delta-rules-for-incremental-maintenance.md)
- [Grouping and aggregation semantics](../../bags-and-nulls/grouping-and-aggregation-semantics.md)

## Sources

- C. Koch, "Incremental query evaluation in a ring of databases", Proceedings of the 29th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2010), pp. 87–98, [doi:10.1145/1807085.1807100](https://doi.org/10.1145/1807085.1807100) (the ring of databases, degree reduction of delta queries and constant work per update for non-nested queries, stated in the abstract).
- C. Koch, Y. Ahmad, O. Kennedy, M. Nikolic, A. Nötzli, D. Lupei and A. Shaikhha, "DBToaster: higher-order delta processing for dynamic, frequently fresh views", The VLDB Journal 23(2) (2014), pp. 253–278, [doi:10.1007/s00778-013-0348-4](https://doi.org/10.1007/s00778-013-0348-4) (the recursive higher-order delta compilation scheme).
