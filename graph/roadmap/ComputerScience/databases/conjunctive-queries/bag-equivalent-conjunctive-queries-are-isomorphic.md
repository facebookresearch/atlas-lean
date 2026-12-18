# Bag-equivalent conjunctive queries are isomorphic

Two conjunctive queries $Q$ and $Q'$ with the same head tuple are bag equivalent, that is,
$Q(D) = Q'(D)$ as bags for every bag database $D$, if and only if they are isomorphic: there are a
one-to-one containment mapping from $Q'$ onto $Q$ and a one-to-one containment mapping from $Q$ onto
$Q'$, where bodies are compared as bags of atoms.

## Remarks

The source's claims beyond the statement above. Deciding bag equivalence of conjunctive queries is
polynomially equivalent to graph isomorphism (Corollary 5.3). By the theorem, two bag-equivalent
conjunctive queries are the same up to a renaming of variables and a reordering of body atoms, so
under bag semantics no conjunctive query can be optimized by removing body atoms (§1, p. 60, and the
discussion after Corollary 5.3, pp. 65–66). Bag equivalence is strictly stronger than equivalence
under set semantics: $Q(X) \leftarrow p(X)$ and $Q'(X) \leftarrow p(X), p(X)$ are equivalent under set
semantics but not bag equivalent, as the bag database holding the tuple $(a)$ of $p$ twice shows
(Example 5.1).

## Depends on

- [Bag containment and bag equivalence of conjunctive queries](bag-containment-and-bag-equivalence-of-cqs.md)
- [Isomorphism of conjunctive queries as bags of atoms](isomorphism-of-conjunctive-queries-as-bags-of-atoms.md)

## Proof depends on

- [Bag semantics of conjunctive queries](bag-semantics-of-conjunctive-queries.md)

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §5, Theorem 5.2, Corollary 5.3, Example 5.1 and the discussion after Corollary 5.3 (pp. 65–66), and §1 (p. 60), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
