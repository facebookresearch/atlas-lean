# Bag containment of conjunctive queries implies set containment, but not conversely

For range-restricted conjunctive queries $Q$ and $Q'$ over the same schema with the same output
arity:

1. if $Q$ is bag contained in $Q'$, then $Q$ is contained in $Q'$ under set semantics, that is, on
   every database whose relations are sets, every answer tuple of $Q$ is an answer tuple of $Q'$;
2. there are conjunctive queries $Q$ and $Q'$ such that $Q$ is contained in $Q'$ under set
   semantics but $Q$ is not bag contained in $Q'$.

Under set semantics the answer of a query on a database whose relations are sets is the set of
tuples $\theta(\bar X)$, for the assignment mappings $\theta$ of the query into the database, $\bar X$
being its head.

## Remarks

The source's claims beyond the statement above. Example 4.2 of the source gives a witness for the
second clause: $Q(X) \leftarrow p(X), q(X)$ and $Q'(X) \leftarrow p(X)$, compared on the bag database
in which $p$ holds the tuple $(a)$ once and $q$ holds it twice. The source also shows that an onto containment
mapping from $Q'$ to $Q$, that is, a map of the variables that takes the head of $Q'$ to the head of $Q$ and every
body atom of $Q'$ to a body atom of $Q$ such that every atom occurs among these images at least as many times as in
the body of $Q$, implies that $Q$ is bag contained in $Q'$ (Proposition 4.4); that the converse holds when no two body
atoms of $Q$ have the same relation name (Theorem 4.6); and that the converse fails in general (Example 4.7).

## Depends on

- [Bag containment of conjunctive queries](bag-containment-of-conjunctive-queries.md)
- [Contained](conjunctive-queries-and-the-chandra-merlin-theor/contained.md), for containment under set semantics.

## Proof depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [Chandra-Merlin containment criterion](conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md), for the containment under set semantics of the witness of the second clause: the identity is a homomorphism from $Q'(X) \leftarrow p(X)$ to $Q(X) \leftarrow p(X), q(X)$.

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §4.1, Proposition 4.1 and Example 4.2 (p. 63), and §4.2, Proposition 4.4, Theorem 4.6 and Example 4.7 (pp. 63–64), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
