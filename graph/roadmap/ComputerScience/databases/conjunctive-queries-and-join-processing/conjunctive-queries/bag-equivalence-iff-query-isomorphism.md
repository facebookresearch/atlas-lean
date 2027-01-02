# Bag equivalence is query isomorphism

Let $Q$ and $Q'$ be conjunctive queries without constants and without inequalities, in which every head variable occurs in the body, over a common relational schema and with heads of the same arity. They have equal answer multiplicities on every finite bag database at every output tuple if and only if a bijection of their variables takes the ordered head of $Q$ to that of $Q'$ and its body to that of $Q'$ as a multiset of atoms. This includes Boolean queries.

## Remarks

The source's claims beyond the statement above. Chaudhuri and Vardi state the condition as a one-to-one containment
mapping from $Q'$ onto $Q$ and a one-to-one containment mapping from $Q$ onto $Q'$, where bodies are compared as bags of
atoms; the page on [bag containment and set containment](bag-containment-implies-set-containment.md) says what a
containment mapping onto a query is. Deciding bag equivalence of conjunctive queries is
[polynomially equivalent to graph isomorphism](bag-equivalence-and-graph-isomorphism.md) (Corollary 5.3). By the theorem, two bag-equivalent
conjunctive queries are the same up to a renaming of variables and a reordering of body atoms, so
under bag semantics no conjunctive query can be optimized by removing body atoms (§1, p. 60, and the
discussion after Corollary 5.3, pp. 65–66). Bag equivalence is strictly stronger than equivalence
under set semantics: $Q(X) \leftarrow p(X)$ and $Q'(X) \leftarrow p(X), p(X)$ are equivalent under set
semantics but not bag equivalent, as the bag database holding the tuple $(a)$ of $p$ twice shows
(Example 5.1).

## Depends on

- [Bag equivalence of conjunctive queries](bag-equivalence-of-conjunctive-queries.md)
- [Isomorphism of conjunctive queries with repeated atoms](isomorphism-of-conjunctive-queries-with-repetitions.md)

## Proof depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [Canon DB](conjunctive-queries-and-the-chandra-merlin-theor/canon-db.md), the canonical database of a query without constants
- [A polynomial has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

A second proof (Green) goes through provenance polynomials:

- [K-relations and positive relational algebra over a semiring](../../provenance-and-incremental-maintenance/k-relations-and-positive-relational-algebra-over-a-semiring.md), for databases annotated with provenance polynomials $\mathbb{N}[X]$, on which a conjunctive query is evaluated by the same sum of products, computed in $\mathbb{N}[X]$.
- [Universality of provenance polynomials](../../provenance-and-incremental-maintenance/universality-of-provenance-polynomials.md): substituting natural numbers for the tags turns the $\mathbb{N}[X]$ answer into the bag answer, which gives that bag equivalence is equivalence on $\mathbb{N}[X]$-annotated databases (Green, Theorem 7.20).
- On the canonical database of a query, with each tuple tagged by its own variable, an $\mathbb{N}[X]$-equivalence yields a containment mapping that is one-to-one and onto as a map of bags of atoms (Green, §5 and the proof of Theorem 7.11).

## Expansion

A good expansion starts by checking the statement against Theorem 5.2 of the source cited below, p. 65. It then separates the reindexing of valuations, which gives one direction, from the converse: freeze the variables, vary the weights of the distinct frozen facts independently, recover the monomial that records the full occurrence counts at the frozen head, and use both directions to obtain a bijection. The canonical database alone records which atoms occur, not how often.

## Sources

- Surajit Chaudhuri and Moshe Y. Vardi, "Optimization of Real Conjunctive Queries", Proceedings of the Twelfth ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1993), pp. 59–70, <https://doi.org/10.1145/153850.153856>; §5, Theorem 5.2, Corollary 5.3, Example 5.1 and the discussion after Corollary 5.3 (pp. 65–66), and §1 (p. 60), in the copy at <https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/p59-chaudhuri.pdf>.
- Todd J. Green, "Containment of Conjunctive Queries on Annotated Relations", Proceedings of the 12th International Conference on Database Theory (ICDT 2009), pp. 296–309, <https://doi.org/10.1145/1514894.1514930>; §5 (containment mappings, canonical databases and their tagged versions), Theorems 7.11 and 7.12 with the proof of Theorem 7.11 in Appendix B, and Theorem 7.20 with its proof in §7.5. Together they prove the theorem, for conjunctive queries that may also contain constants; the paper credits the statement to Chaudhuri and Vardi (§7.2, after Theorem 7.6, and §8), in the author's copy at <https://web.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf>.
