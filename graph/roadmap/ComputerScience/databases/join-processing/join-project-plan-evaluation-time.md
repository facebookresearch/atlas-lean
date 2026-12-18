# A join-project plan from a fractional cover bound

Let $Q = R_1(A_1) \bowtie \cdots \bowtie R_m(A_m)$ be a full natural join, where $A_i$ is the
attribute set of $R_i$. Write $|Q| = \sum_{i=1}^m |A_i|$ and let $\rho^*(Q)$ be the minimum
weight of a fractional edge cover of $Q$. For an instance $D$ of the query schema $\sigma$,
write $|D| = \sum_{R \in \sigma}|R(D)|$ for the total number of input tuples, with each
relation a finite set. Attribute domains are countably infinite.

There is a polynomial-time algorithm that takes $Q$ alone and returns a join-project plan
for $Q$. On every $D$ the plan computes the full answer $Q(D)$, with evaluation time
on a uniform-cost random access machine bounded asymptotically by

$$
O\!\left(|Q|^2\,|D|^{\rho^*(Q)+1}\right).
$$

## Expansion

The running-time statement needs the uniform-cost representation of relations and the
binary join and projection costs of Fact 5, where the size of a relation is its arity times
its number of tuples.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Join plans and join-project plans](join-plans-and-join-project-plans.md)

## Proof depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, [*Size Bounds and Query Plans for Relational Joins*](http://www.cs.bme.hu/~dmarx/papers/atserias-sicomp2013-joins.pdf), SIAM J. Comput. 42(4) (2013), §2, pp. 1741–1742; §3.2, Fact 5 and Theorem 6, p. 1745.
