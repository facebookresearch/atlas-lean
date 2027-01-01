# Direct-access evaluation of prefix joins

Let $Q=\bowtie_{i=1}^m R_i(A_i)$ be a full natural join of finite set relations, with $m\ge1$ and every $A_i$ nonempty. Put $s=\sum_i |A_i|$ and let $N$ count the input tuples, each relation in the schema counted once. Order the attributes as $v_1,\ldots,v_n$ and put $S_j=\{v_1,\ldots,v_j\}$.

Use a uniform-cost RAM with unit-cost equality and copying of attribute values, and unit-cost arithmetic and indirect access on indices and addresses large enough for the computation. Relations are explicit lists without duplicates. The query plan specifies column positions, including the order on each relation induced by the attribute order.

Consider the plan that processes stages $j=1,\ldots,n$ and successively joins on the right the projections $\pi_{A_i\cap S_j}R_i$ for $v_j\in A_i$, starting with the first projection. For $N\ge1$ one can evaluate it deterministically, including input processing and output, in time

$$
O\bigl(s^2N^2+s^2N^{\rho^*(Q)+1}\bigr).
$$

This allows $O(s^2N^2)$ preprocessing for the input and its projections. No prebuilt indexes or expected-time hashing assumption is needed. With $N=0$ the empty answer can be returned after inspecting the input lengths.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Join plans and join-project plans](join-plans-and-join-project-plans.md)
- [Cost conventions for full join algorithms](../../../join-processing/full-join-cost-conventions.md)

## Proof depends on

- [One projection per attribute incidence in a join plan](one-projection-per-attribute-incidence.md)

## Expansion

Use one tree of prefixes per input occurrence. Account for initializing the child arrays, for extracting the projections without duplicates and for materializing each binary join.

## Sources

Derived here. For the evaluation bound see A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, arXiv:1711.03860v1, §3.2, Fact 5 and Theorem 6, pp. 8–9.
