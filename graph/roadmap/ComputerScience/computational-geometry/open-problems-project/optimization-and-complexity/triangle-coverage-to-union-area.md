# Reducing triangle coverage to triangle union area

Given $n$ closed filled planar triangles and a further closed triangle $T$ of positive area, one can decide whether the triangles cover $T$ by computing the union area of one family of $O(n)$ triangles, with $O(n)$ additional time on the real RAM.

## Proof sketch

Gajentaan and Overmars clip each input triangle to $T$ and split the resulting polygonal pieces into triangles. This takes linear time. They compute the area of the new union and compare it with the area of $T$.

## Depends on

- [The triangle union area problem](triangle-union-area.md).
- [The real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md) (the machine model only).

## Proof depends on

- [Testing triangle coverage by clipped area](clipped-area-test-for-triangle-coverage.md).

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), §6.2, p. 175, Theorem 6.5 and the clipping construction it takes from the proof of Theorem 6.3.
