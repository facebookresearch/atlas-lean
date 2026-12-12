# ALLDIFFERENT and cardinality constraints

Propagation of ALLDIFFERENT by bipartite matchings and of global cardinality constraints by network flows, decompositions of both, and the variants whose propagation is NP-hard.

- [The ALLDIFFERENT constraint and its value graph](alldifferent-constraint.md)
- [Generalized arc consistency of ALLDIFFERENT by matchings](alldifferent-gac-matching-criterion.md)
- [Régin's filtering algorithm for ALLDIFFERENT](alldifferent-gac-filtering-algorithm.md)

### Hall-interval decompositions

These decompositions use local consistency on Boolean tests and integer sums, not unit propagation on clauses. For each integer interval $I$ represented in the decomposition, every variable whose domain is contained in $I$ forces its membership indicator to one. If more than $|I|$ indicators are forced to one, their sum violates the interval's capacity inequality, so propagation detects failure. If exactly $|I|$ domains are contained in $I$, they reserve its values for those variables. The two decompositions differ in how that reservation prunes the other domains.

- [Hall's marriage theorem for a finite family of finite sets](halls-marriage-theorem-for-finite-families.md)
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
