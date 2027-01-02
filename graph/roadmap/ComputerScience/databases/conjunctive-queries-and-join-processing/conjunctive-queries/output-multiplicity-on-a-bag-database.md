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

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §2 (bags and multiplicities, p. 60), §3.2 (logical conjunctive queries, assignment mappings, the result due to an assignment mapping and $Q(D)$, pp. 61–62) and §7 (set-valued databases, p. 67), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
- Mahmoud Abo Khamis, Phokion G. Kolaitis, Hung Q. Ngo and Dan Suciu, "Bag Query Containment and Information Theory", PODS 2020, <https://doi.org/10.1145/3375395.3387645>; §2.1, paragraphs "Bag-Set Semantics" and "Bag-bag Semantics", pp. 3–4, of arXiv:1906.09727v3 (the copy read), <https://arxiv.org/abs/1906.09727v3>, for the bag-set case, where the multiplicity of an answer is a number of homomorphisms into a database without duplicates.
- Todd J. Green, "Containment of Conjunctive Queries on Annotated Relations", Proceedings of the 12th International Conference on Database Theory (ICDT 2009), pp. 296–309, <https://doi.org/10.1145/1514894.1514930>; §2, for the conventions above: argument tuples whose arities are those of their relation names, every head variable occurring in the body, the body as a bag of atoms, Boolean queries as those with empty head, and the evaluation formula (1) with $K = \mathbb{N}$, in the author's copy at <https://web.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf>.
- Background: M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo and D. Suciu, *Bag Query Containment and Information Theory*, PODS 2020, §1 (not read; unverified).
