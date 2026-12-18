# Query answering over transitive relations with disjunctive inclusion dependencies

A fixed [origin-constrained tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/origin-constrained-quadrant-tiling.md) reduces to open-world query answering with one transitive relation and disjunctive inclusion dependencies. The reduction first uses a signature whose relations all have arity at most two and a union of conjunctive queries; a Boolean-flag construction then replaces that union by one conjunctive query, at the cost of two ternary base relations.

- [Encoding quadrant tiling with disjunctive inclusion dependencies over a transitive relation](transitive-did-tiling-reduction.md)
- [Query answering over a transitive relation with disjunctive inclusion dependencies and a union of conjunctive queries is undecidable](owqa-transitive-dids-ucq-undecidable.md)
- [The tiling encoding over a transitive relation can use one conjunctive query](transitive-did-ucq-to-cq-reduction.md)
- [Query answering over a transitive relation with disjunctive inclusion dependencies and a conjunctive query is undecidable](owqa-transitive-dids-cq-undecidable.md)

In contrast, the same source proves query answering over transitive relations decidable for base-frontier-guarded TGDs and unions of conjunctive queries (Theorem 3.1). It relates these results to earlier work of Gottlob, Pieris and Tendera (2013), who showed that query answering for the guarded fragment with transitive relations only in guards is undecidable, even on arity-two signatures (Section 1, p. 192, and Section 6.1.6, p. 234).

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Sections 1 and 6 and Appendix E.
- Georg Gottlob, Andreas Pieris and Lidia Tendera, "Querying the guarded fragment with transitivity", in *Automata, Languages, and Programming (ICALP 2013)*, Lecture Notes in Computer Science, Springer, 2013, pp. 287–298, doi:[10.1007/978-3-642-39212-2_27](https://doi.org/10.1007/978-3-642-39212-2_27): its Theorem 2 and Corollary 1, as the JAIR article describes them in Section 6.1.6, p. 234.
- The conference version: Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", in *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 893–898, 2016.
