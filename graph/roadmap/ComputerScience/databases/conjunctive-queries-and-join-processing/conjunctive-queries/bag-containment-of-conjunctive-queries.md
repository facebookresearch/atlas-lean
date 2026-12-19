# Bag containment of conjunctive queries

Let $Q,Q'$ be conjunctive queries without constants and without inequalities, in which every head variable occurs in the body, over the same relational schema and with equal head arity. Write $M_Q(D,t)$ for the multiplicity of output tuple $t$ on a finite bag database $D$. Then $Q$ is **bag-contained** in $Q'$, written $Q\subseteq_b Q'$, if

$$
M_Q(D,t)\le M_{Q'}(D,t)
$$

for every such $D$ and every tuple $t$ of that arity. This quantifies over arbitrary natural fact multiplicities, not only zero and one. At arity zero there is a single comparison per database, for the empty tuple.

$Q$ is **bag-set contained** in $Q'$, written $Q\subseteq_{bs}Q'$, if the same inequality holds for every tuple $t$ and every such database $D$ whose relations are sets, that is, in which every fact multiplicity is zero or one (bag-set semantics).

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for conjunctive queries without constants
- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the definition against §4.1 of the source cited below, and relates it to containment under set semantics.

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §4.1 (bag containment, p. 63) and §7.1 (bag-set containment, p. 67), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
- Mahmoud Abo Khamis, Phokion G. Kolaitis, Hung Q. Ngo and Dan Suciu, "Bag Query Containment and Information Theory", PODS 2020, <https://doi.org/10.1145/3375395.3387645>; §2.1, containment under bag-set semantics and Problem 2.1, p. 4, of arXiv:1906.09727v3 (the copy read), <https://arxiv.org/abs/1906.09727v3>.
- Todd J. Green, "Containment of Conjunctive Queries on Annotated Relations", Proceedings of the 12th International Conference on Database Theory (ICDT 2009), pp. 296–309, <https://doi.org/10.1145/1514894.1514930>; §4, Definition 4.1, containment of queries on $K$-relations, which for $K = \mathbb{N}$ is bag containment, in the author's copy at <https://web.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf>.
