# A join-project plan from a fractional cover bound

Let $Q = R_1(A_1) \bowtie \cdots \bowtie R_m(A_m)$ be a full natural join with $m \ge 1$.
For each $i$, the attribute set $A_i$ of $R_i$ is nonempty.
Write $|Q| = \sum_{i=1}^m |A_i|$ and let $\rho^*(Q)$ be the minimum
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

Check the representation assumptions against Fact 5 and Theorem 6, pp. 8–9. The direct-access implementation uses a quadratic preprocessing allowance rather than assuming linear join and projection costs. For positive input size this cost is absorbed because the cover weight is at least one. Treat empty input separately. A size measure for nullary inputs must also count those inputs.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Join plans and join-project plans](join-plans-and-join-project-plans.md)
- [Cost conventions for full join algorithms](../../../join-processing/full-join-cost-conventions.md)

## Proof depends on

- [One projection per attribute incidence in a join plan](one-projection-per-attribute-incidence.md)
- [Direct-access evaluation of prefix joins](direct-access-evaluation-of-prefix-joins.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), author version [arXiv:1711.03860v1](https://arxiv.org/abs/1711.03860v1), §2, p. 5; §3.2, Fact 5 and Theorem 6 and its proof, pp. 8–9.
