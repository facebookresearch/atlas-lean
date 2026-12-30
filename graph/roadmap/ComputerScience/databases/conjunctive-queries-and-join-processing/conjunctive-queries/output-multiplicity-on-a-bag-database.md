# Answer multiplicity of a conjunctive query on a bag database

Let $Q(\bar h)\mathrel{:-} A_1,\ldots,A_m$ be a conjunctive query without constants or inequalities over a finite relational schema. Write $V$ for its set of body variables. The head $\bar h$ is an ordered tuple of $k$ variables from $V$, possibly with repetitions. Let $D$ assign a natural multiplicity $D(B)$ to each ground fact $B$ over a set of values $U$. Only finitely many facts have positive multiplicity.

Write $\operatorname{adom}(D)$ for the values occurring in facts of positive multiplicity. Let $S_Q(D)$ be the set of maps $\theta\colon V\to\operatorname{adom}(D)$ such that $D(\theta(A_j))>0$ for each body position $j$. The map acts on tuples entry by entry.

The **answer bag** is the bag union of the contributions of the assignments in $S_Q(D)$. For each $t\in U^k$, define its multiplicity by the sum

$$
M_Q(D,t)=\sum_{\substack{\theta\in S_Q(D)\\ \theta(\bar h)=t}}
\prod_{j=1}^{m}D(\theta(A_j)).
$$

The sum is finite because the body and the active domain are finite. The product uses one factor per occurrence of an atom. Assignments that differ only on variables omitted from the head contribute separately to the same tuple.

An empty sum gives zero, including when $t$ assigns different values to two positions of the same head variable. A Boolean query has just one possible output tuple $()$. With an empty body the empty assignment contributes one copy of $()$.

**Source caveat.** The convention excluding constants and the formula for bag union over assignments remain to be checked against §2 and §3.2, respectively, of the first reference below.

## Depends on

- [Contribution of a body assignment to the answer bag](contribution-of-a-body-assignment.md)
- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md), for bag union

## Proof depends on

None.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §2, p. 60, and §3.2, pp. 61–62 (not read; unverified).
- Background: M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo and D. Suciu, *Bag Query Containment and Information Theory*, PODS 2020, §1 (not read; unverified).
