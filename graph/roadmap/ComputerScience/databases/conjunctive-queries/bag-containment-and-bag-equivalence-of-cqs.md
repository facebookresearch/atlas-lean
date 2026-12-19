# Bag containment and bag equivalence of conjunctive queries

Let $Q$ and $Q'$ be range-restricted conjunctive queries over the same schema with the same output
arity, with answers $Q(D)$ and $Q'(D)$ under bag semantics, where $D$ ranges over the bag databases
over that schema.

- $Q$ is **bag contained** in $Q'$, written $Q \le_b Q'$, if for every bag database $D$ the bag
  $Q(D)$ is a subbag of $Q'(D)$: $|t|_{Q(D)} \le |t|_{Q'(D)}$ for every tuple $t$.
- $Q$ and $Q'$ are **bag equivalent**, written $Q \equiv_b Q'$, if $Q(D)$ and $Q'(D)$ are equal bags,
  $|t|_{Q(D)} = |t|_{Q'(D)}$ for every tuple $t$, for every bag database $D$. Equivalently,
  $Q \le_b Q'$ and $Q' \le_b Q$.
- $Q$ is **bag-set contained** in $Q'$, written $Q \le_{bs} Q'$, if $|t|_{Q(D)} \le |t|_{Q'(D)}$ for
  every tuple $t$ and every database $D$ whose relations are sets (bag-set semantics).

**Other settings.** The pages on the undecidability of bag containment, which link this page, work
in a wider setting: Boolean queries that may contain constants and, on some of these pages,
inequalities, evaluated on finite relational structures whose relations are sets, by counting the
homomorphisms into the structure that fix the constants, with inequalities read over the whole
domain of the structure. Each of those pages states its own setting. For a Boolean query without
constants or inequalities every variable occurs in a body atom, so such a homomorphism is an
assignment mapping in the sense of the linked bag semantics page, and its count is the bag-set value
defined there.

## Depends on

- [Bag semantics of conjunctive queries](bag-semantics-of-conjunctive-queries.md)

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §2 (subbags, p. 60), §4.1 (bag containment, p. 63), §5 (bag equivalence, p. 65) and §7.1 (bag-set containment, p. 67), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
- Mahmoud Abo Khamis, Phokion G. Kolaitis, Hung Q. Ngo and Dan Suciu, "Bag Query Containment and Information Theory", PODS 2020, <https://doi.org/10.1145/3375395.3387645>; §2.1, containment under bag-set semantics and Problem 2.1, p. 4, of arXiv:1906.09727v3 (the copy read), <https://arxiv.org/abs/1906.09727v3>.
- Todd J. Green, "Containment of Conjunctive Queries on Annotated Relations", Proceedings of the 12th International Conference on Database Theory (ICDT 2009), pp. 296–309, <https://doi.org/10.1145/1514894.1514930>; §4, Definition 4.1, containment of queries on $K$-relations, which for $K = \mathbb{N}$ is bag containment, in the author's copy at <https://web.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf>.
