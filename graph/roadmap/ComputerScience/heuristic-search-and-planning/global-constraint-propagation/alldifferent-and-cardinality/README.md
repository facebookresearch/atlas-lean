# ALLDIFFERENT and cardinality constraints

Propagation of ALLDIFFERENT by bipartite matchings and of global cardinality constraints by network flows, decompositions of both, and the variants whose propagation is NP-hard.

- [The ALLDIFFERENT constraint and its value graph](alldifferent-constraint.md)
- [Generalized arc consistency of ALLDIFFERENT by matchings](alldifferent-gac-matching-criterion.md)
- [Régin's filtering algorithm for ALLDIFFERENT](alldifferent-gac-filtering-algorithm.md)

### Hall-interval decompositions

These decompositions use local consistency on Boolean tests and integer sums, not unit propagation on clauses. An interval containing more domains than values signals failure; a Hall interval containing exactly as many reserves its values for those variables. The two decompositions differ in how that reservation prunes the other domains.

- [Hall intervals for ALLDIFFERENT](hall-interval.md)
- [A Hall interval excludes values for the other variables](hall-interval-exclusion.md)
- [The Hall-interval criterion for bounds consistency](hall-interval-bounds-criterion.md)
- [Hall-interval tests for the existence of range supports](hall-interval-support-tests.md)
- [Interval-membership decomposition of ALLDIFFERENT](interval-membership-decomposition.md)
- [Interval-membership propagation enforces range consistency of ALLDIFFERENT](range-consistency-by-interval-membership.md)
- [Threshold decomposition of ALLDIFFERENT](threshold-decomposition.md)
- [Bounds and domain consistency agree on Boolean interval capacities](boolean-interval-capacity-consistency.md)
- [Threshold propagation enforces bounds consistency of ALLDIFFERENT](bounds-consistency-by-thresholds.md)

### Other decompositions and cardinality constraints

- [ALLDIFFERENT has no polynomial-size CNF decomposition](alldifferent-has-no-polynomial-cnf-decomposition.md)
- [Global cardinality constraint and its value network](global-cardinality-constraint.md)
- [Generalized arc consistency of the global cardinality constraint by flows](gcc-gac-via-flows.md)
- [Generalized arc consistency of the extended global cardinality constraint is NP-hard](extended-gcc-gac-np-hard.md)
- [Generalized arc consistency of NVALUE is NP-hard](nvalue-gac-np-hard.md)
