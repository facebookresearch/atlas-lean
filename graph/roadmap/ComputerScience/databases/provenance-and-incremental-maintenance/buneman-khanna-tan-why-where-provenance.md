# Buneman-Khanna-Tan: why- and where-provenance

For unions of conjunctive queries, the minimal witnesses of an answer, its why-provenance, are a semantic notion invariant under query equivalence, whereas where-provenance, the source locations from which an output value is copied, depends on how the query is written.

**Theorem (Buneman, Khanna and Tan, 2001).** Buneman, Khanna and Tan work in a deterministic tree data model that contains relational instances as a special case; consider here a relational database $D$ (a finite set of facts) and a query $Q$ that is a union of conjunctive queries. For an output tuple $t \in Q(D)$, the *witness basis* $\mathrm{Wit}(Q, D, t)$ is the set of subsets of $D$ of the form $\{\nu(\alpha) : \alpha \text{ an atom of } q\}$, where $q$ is a disjunct of $Q$ and $\nu$ is a valuation of its variables into the domain of $D$ with $\nu(q) \subseteq D$ and $\nu$ mapping the head of $q$ to $t$; a *witness* is any $W \subseteq D$ with $t \in Q(W)$. Then:

1. the minimal elements (under inclusion) of $\mathrm{Wit}(Q, D, t)$ are exactly the minimal witnesses of $t$, that is, the inclusion-minimal sets $W \subseteq D$ with $t \in Q(W)$; consequently, if $Q \equiv Q'$, then for every database $D$ and every output $t$ the minimal elements of $\mathrm{Wit}(Q, D, t)$ and of $\mathrm{Wit}(Q', D, t)$ coincide, so the minimal witness basis is invariant under query equivalence;
2. *where-provenance*, which assigns to each output value the source locations from which the query copies it, is not invariant under query equivalence: for a relation $R$ with attribute $A$, the queries returning the constant $5$ for each tuple of $R$ with $A = 5$, and returning the attribute $A$ of each tuple of $R$ with $A = 5$, are equivalent, but the output value $5$ is copied from the $A$-field of a source tuple only in the second.

## Expansion

For item 1, every element of the witness basis is a witness, since the valuation shows $t \in Q(W)$; conversely, if $t \in Q(W)$ for some $W \subseteq D$, some disjunct has a valuation into $W$ producing $t$, and its image is an element of the witness basis contained in $W$. Hence the minimal elements of the witness basis and the minimal witnesses coincide, and the latter are defined only through the function $W \mapsto Q(W)$, which equivalent queries share. Item 2 is the displayed example: where-provenance follows the syntax of the query, which records where a value is copied from, and constants in the query are not source locations.

Key unstated prerequisites needed before this node is ready for formalization:

- Witnesses, the witness basis of a union of conjunctive queries and valuations into a database.
- Locations of values and the syntactic propagation of locations defining where-provenance.
- Monotonicity of unions of conjunctive queries.

## Depends on

None.

## Proof depends on

- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Conjunctive queries are preserved under homomorphisms](../conjunctive-queries/conjunctive-queries-are-preserved-under-homomorphisms.md)

## Sources

- P. Buneman, S. Khanna and W.-C. Tan, "Why and where: a characterization of data provenance", Database Theory (ICDT 2001), Lecture Notes in Computer Science 1973, Springer, 2001, pp. 316–330, [doi:10.1007/3-540-44503-X_20](https://doi.org/10.1007/3-540-44503-X_20) (invariance of the witness basis under query equivalence and the characterization of where-provenance for traceable queries).
