# Can triangle union area be computed in truly subquadratic time?

Is there a constant $\varepsilon>0$ and a real-RAM algorithm that, given $n$ filled triangles in the Euclidean plane, computes the exact area of their union in $O(n^{2-\varepsilon})$ time? This is the triangle-area instance of [TOPP Problem 11](https://topp.openproblem.net/p11), which asks which 3SUM-hard geometric problems admit such a bound. The requested saving is a fixed power of $n$, not just a logarithmic factor.

## Depends on

- [The triangle union area problem](triangle-union-area.md).
- [The real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md) (the machine model only).

## Proof depends on

None.

## Sources

- The Open Problems Project, [Problem 11: 3SUM Hard Problems](https://topp.openproblem.net/p11), revision of December 5, 2026, “Statement” and “Status/Conjectures”.
- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), pp. 166 and 175: the real-RAM model and problem *Triangle-measure*.
