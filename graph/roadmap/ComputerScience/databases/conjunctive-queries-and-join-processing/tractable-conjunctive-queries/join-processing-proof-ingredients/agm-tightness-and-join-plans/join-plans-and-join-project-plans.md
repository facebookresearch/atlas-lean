# Join plans and join-project plans

For a full natural join query $Q$, a join plan over its schema is a finite tree with relation
names from $Q$ at the leaves and a binary natural join at each internal node. The same name
may occur more than once. A join-project plan also allows a unary node that projects its
child's relation onto a subset of the child's attributes.

On a database $D$, a leaf named $R$ has value $R(D)$, a finite set of tuples. Each internal
node applies its operation to the values of its children, with projection taking the set of
restricted tuples. The subtree rooted at any node, including a leaf or the root, is a subplan.
A plan is a plan **for** $Q$ if its root has value $Q(D)$ on every database $D$ over the schema.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Relational algebra queries](../../../../relational-algebra/expr.md)
- [Natural join](../../../../relational-algebra/join.md)
- [Projection of a relation](../../../../relational-algebra/project.md)
- [Value of a query](../../../../relational-algebra/eval-2.md)
- [Full natural join](../../../join-processing/full-join.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), author version [arXiv:1711.03860v1](https://arxiv.org/abs/1711.03860v1), §2, p. 5.
