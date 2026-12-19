# Bag-equivalent conjunctive queries are isomorphic

Two range-restricted conjunctive queries $Q$ and $Q'$ over the same schema, with the same head tuple,
are bag equivalent, that is,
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
- [K-relations and positive relational algebra over a semiring](../provenance-and-incremental-maintenance/k-relations-and-positive-relational-algebra-over-a-semiring.md), for databases annotated with provenance polynomials $\mathbb{N}[X]$, on which a conjunctive query is evaluated by the same sum of products, computed in $\mathbb{N}[X]$.
- [Universality of provenance polynomials](../provenance-and-incremental-maintenance/universality-of-provenance-polynomials.md): substituting natural numbers for the tags turns the $\mathbb{N}[X]$ answer into the bag answer, which gives that bag equivalence is equivalence on $\mathbb{N}[X]$-annotated databases (Green, Theorem 7.20).
- [Canon DB](conjunctive-queries-and-the-chandra-merlin-theor/canon-db.md): the canonical database of a query, with each tuple tagged by its own variable, on which an $\mathbb{N}[X]$-equivalence yields a containment mapping that is one-to-one and onto as a map of bags of atoms (Green, §5 and the proof of Theorem 7.11).

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §5, Theorem 5.2, Corollary 5.3, Example 5.1 and the discussion after Corollary 5.3 (pp. 65–66), and §1 (p. 60), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
- Todd J. Green, "Containment of Conjunctive Queries on Annotated Relations", Proceedings of the 12th International Conference on Database Theory (ICDT 2009), pp. 296–309, <https://doi.org/10.1145/1514894.1514930>; §5 (containment mappings, canonical databases and their tagged versions), Theorems 7.11 and 7.12 with the proof of Theorem 7.11 in Appendix B, and Theorem 7.20 with its proof in §7.5. Together they prove the theorem, for conjunctive queries that may also contain constants; the paper credits the statement to Chaudhuri and Vardi (§7.2, after Theorem 7.6, and §8), in the author's copy at <https://web.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf>.
