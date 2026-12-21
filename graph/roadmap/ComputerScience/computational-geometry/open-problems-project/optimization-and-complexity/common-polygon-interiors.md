# A logarithmic saving for common polygon interiors

Given a constant number of simple polygons in the plane with $n$ vertices in total, one can decide whether some point lies in the interior of every polygon in time

$$
O\!\left(\frac{n^2}{\log n}(\log\log n)^{O(1)}\right).
$$

The test is for a point strictly inside all the polygons, not merely for a shared boundary point. Chan’s real RAM stores an input real or a $w$-bit integer or pointer in a word, with $w=\Omega(\log n)$. The operations on real inputs are sign tests of bounded-degree polynomials in a bounded number of inputs. For the extra constant-arity word operations Chan uses table lookup with $w$ a sufficiently small constant times $\log n$, including the preprocessing cost.

## Remarks

The source's claims beyond the statement above. Chan (§1, pp. 3–4) also classifies the problem as 3SUM-hard. That direction would use a polygon solver to decide 3SUM. A separate bound on the work and instance sizes of that hardness reduction still needs a source; the running time above is not such a bound.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Jordan curve theorem for polygons](../../polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Filled triangle](../../delaunay-triangulations/filled-triangle.md)

Chan’s Corollary 7.4 supplies the reverse range-searching bound. For two families of $n$ segments, disjoint within each family, and $n$ triangles, the output gives the number of containing triangles at each intersection between the two families. It can represent the counts implicitly, with constant-time access per intersection and an explicit minimum or maximum. Chan describes the geometric algorithms first for nondegenerate inputs (§6, opening paragraphs).

## Expansion

State the offline reverse range problem with its implicit output convention and separate its bound from the reduction of polygon intersection to it. Account for the vertex tests and boundary cases in passing from counts to a common interior point.

## Sources

- Timothy M. Chan, [*More Logarithmic-Factor Speedups for 3SUM, (median,+)-Convolution, and Some Geometric 3SUM-Hard Problems*](https://tmc.web.engr.illinois.edu/3sum.pdf), ACM Transactions on Algorithms 16(1), 2020, author’s version of 9 September 2019, abstract (interiors), §1, pp. 3–4, problems (v) and (vii) and the reduction between them, §2, p. 4 (model), §7.3, Corollary 7.4.
