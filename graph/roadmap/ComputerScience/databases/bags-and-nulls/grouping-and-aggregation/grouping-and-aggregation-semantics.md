# Grouping and aggregation semantics

This node covers grouping and aggregation over finite bags and the rewrite that performs aggregation
before a join. For partial aggregates, see
[Combining partial aggregates over a partition](combining-partial-aggregates-over-a-partition.md).

## Expansion

1. Establish equality of the early and late result bags for any aggregate on left argument tuples when,
   in the join, the final grouping attributes determine the left grouping and join attributes (FD1),
   and those left attributes together with the right grouping attributes determine the right row
   occurrence (FD2).
2. Cover the case of FD1 and an equijoin on a full candidate key of the right relation without assuming
   a foreign key.
3. Include a common final projection with or without duplicate elimination, keeping the convention that
   an empty input produces no group and excluding SQL nulls, global aggregates on empty inputs and
   necessity claims.

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)
- [Grouping a finite bag by attributes](grouping-a-finite-bag-by-attributes.md)

## Sources

- Foundations of Databases (Abiteboul, Hull, Vianu) — Abiteboul, Hull, Vianu; authors' free web edition (webdam.inria.fr/Alice). <http://webdam.inria.fr/Alice/pdfs/all.pdf> Background reference.
- Performing Group-By before Join (Yan and Larson), manuscript copy, Section 4.3 (functional dependencies), Section 5, Theorem 1 and Theorem 2 (the aggregation columns belong to the first relation). <https://cs.uwaterloo.ca/~gweddell/cs848/YanLarson.pdf>
