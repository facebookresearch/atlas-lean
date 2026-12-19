# Isomorphism of conjunctive queries as bags of atoms

Let $Q$ and $Q'$ be conjunctive queries over variables and over the same schema, with the same head
tuple $\bar X$, whose
variables are the distinguished variables, and read each body as a bag of atoms.

- A **containment mapping** from $Q'$ to $Q$ is a map $\sigma$ from the variables of $Q'$ to the
  variables of $Q$ that fixes every distinguished variable and sends every body atom
  $C(\bar Y)$ of $Q'$ to a body atom $C(\sigma(\bar Y))$ of $Q$; it is a homomorphism from $Q'$
  to $Q$ that maps the head $\bar X$ to itself.
- For such a $\sigma$, let $\sigma(Q')$ be the bag of the atoms $C(\sigma(\bar Y))$, one for each
  occurrence of a body atom $C(\bar Y)$ of $Q'$. The mapping $\sigma$ is **onto** $Q$ if the body of
  $Q$ is a subbag of $\sigma(Q')$: every atom occurs in $\sigma(Q')$ at least as many times as in the
  body of $Q$.
- $Q$ and $Q'$ are **isomorphic** if there is a one-to-one containment mapping from $Q'$ onto $Q$
  and a one-to-one containment mapping from $Q$ onto $Q'$.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md)
- [Conjunctive-query homomorphism](conjunctive-queries-and-the-chandra-merlin-theor/hom.md)

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §3.2 (the body as a bag of atoms, distinguished variables, p. 62), §4.2 (containment mappings and onto containment mappings, pp. 63–64) and §5 (isomorphic queries, p. 65), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
