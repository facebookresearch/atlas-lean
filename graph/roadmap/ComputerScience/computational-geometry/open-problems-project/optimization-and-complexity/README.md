# Geometric optimization and complexity

## TOPP 11: 3SUM-hard geometry

[Problem 11](https://topp.openproblem.net/p11) asks which 3SUM-hard geometric problems admit a running time of $O(n^{2-\varepsilon})$ for a fixed $\varepsilon>0$. One example is triangle union area. The reduction runs from 3SUM to the area problem: an area algorithm can answer a 3SUM query. The reduction does not give an area algorithm from a 3SUM algorithm.

- [Reductions with a constant number of linear-size instances](linear-size-oracle-reductions.md)
- [3SUM-hardness in computational geometry](gajentaan-overmars-3sum-hardness.md)
- [The triangle union area problem](triangle-union-area.md)
- [Reducing three-line collinearity to strip coverage](geombase-to-strip-coverage.md)
- [Reducing strip coverage to triangle coverage](strip-coverage-to-triangle-coverage.md)
- [Reducing three-set 3SUM to triangle coverage](three-sum-to-triangle-coverage.md)
- [Testing triangle coverage by clipped area](clipped-area-test-for-triangle-coverage.md)
- [Reducing triangle coverage to triangle union area](triangle-coverage-to-union-area.md)
- [3SUM-hardness of triangle union area](three-sum-hardness-of-triangle-union-area.md)
- [Can triangle union area be computed in truly subquadratic time?](truly-subquadratic-triangle-union-area.md)

The distinction between saving logarithms and saving a power matters here. [Grønlund and Pettie](https://doi.org/10.1145/3185378) (Theorem 1.1; [arXiv version](https://arxiv.org/abs/1404.0799v3)) gave a deterministic real-RAM algorithm for testing whether three elements of a set of $n$ reals sum to zero, in time $O(n^2(\log\log n/\log n)^{2/3})$. [Chan](https://doi.org/10.1145/3363541) (§§1–3) gave a deterministic bound of $O((n^2/\log^2 n)(\log\log n)^{O(1)})$ for three sets of $n$ real numbers with the test $a+b=c$. Chan also obtained a logarithmic saving for a geometric decision problem: for a fixed number of simple polygons with $n$ vertices, testing whether their interiors have a common point takes $O((n^2/\log n)(\log\log n)^{O(1)})$ time (abstract and §1(v)). This is not a computation of triangle union area.

For other formulations, see [the integer 3SUM hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md), [distinct-position 3SUM and three-set instances](../../../algebraic-and-numerical-algorithms/three-sum-reductions/three-sum-as-three-set-problems.md), and [the real RAM and real 3SUM hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md). The geometric question assumes none of these hypotheses.

## Other optimization and complexity problems

- TOPP 33: [Separating two sums of square roots](separating-two-sums-of-square-roots.md)
- TOPP 35: [Minimum completion time for metric freeze-tag](minimum-completion-time-for-metric-freeze-tag.md)
- TOPP 41: [Sorting a sumset](sorting-a-sumset.md)
- TOPP 48: [Minimum-length spanning trees of degree four](minimum-length-spanning-trees-of-degree-four.md)
- TOPP 49: [The longest Euclidean tour](the-longest-euclidean-tour.md)
- TOPP 53: [Fewest turns in a grid cycle cover](fewest-turns-in-a-grid-cycle-cover.md)
- TOPP 54: [Shortest tours of solid grid graphs](shortest-tours-of-solid-grid-graphs.md)
- TOPP 55: [Packing congruent rectangles on a pallet](packing-congruent-rectangles-on-a-pallet.md)
- TOPP 56: [Unit-square packing inside a simple polygon](unit-square-packing-inside-a-simple-polygon.md)
- TOPP 68: [A rolling die on a fully labeled rectangle](a-rolling-die-on-a-fully-labeled-rectangle.md)
