# One projection per attribute incidence in a join plan

Let $Q=\bowtie_{i=1}^m R_i(A_i)$ be a full natural join of finite set relations, with $m\ge1$ and every $A_i$ nonempty. Put $s=\sum_i |A_i|$ and let $N$ count the input tuples, each relation in the schema counted once. Order the attributes as $v_1,\ldots,v_n$ and put $S_j=\{v_1,\ldots,v_j\}$.

At stage $j$, append one factor $\pi_{A_i\cap S_j}R_i$ for each $i$ with $v_j\in A_i$, in any order. Start with the very first factor and join each subsequent factor on the right of the accumulated result. This is a join-project plan for $Q$ with $s$ relation leaves, $s$ projections (including identity projections) and $s-1$ binary joins. It can be written in polynomial time from the query alone.

At the end of every stage $j\ge1$ the accumulated relation is

$$
\mathop{\bowtie}_{i:\, A_i\cap S_j\ne\varnothing}\pi_{A_i\cap S_j}R_i.
$$

For $N\ge1$ its cardinality is at most $N^{\rho^*(Q)}$, where $\rho^*(Q)$ is the minimum fractional edge cover weight. Every intermediate relation has at most $N^{\rho^*(Q)+1}$ tuples. If $N=0$ all relations in the plan are empty.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Join plans and join-project plans](join-plans-and-join-project-plans.md)
- [Natural join](../../../../relational-algebra/join.md)
- [Projection of a relation](../../../../relational-algebra/project.md)

## Proof depends on

- [AGM output-size bound for join queries](../../../join-processing/agm-output-size-bound-for-join-queries.md)

## Expansion

Show why earlier projections of an occurrence are redundant once its latest projection has been joined. Distinguish the first join in a stage from the subsequent filters.

## Sources

Derived here. For the evaluation bound see A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, arXiv:1711.03860v1, §3.2, Fact 5 and Theorem 6, pp. 8–9.
