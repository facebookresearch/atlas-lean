# 3SUM-hardness of triangle union area

Computing the area of the union of planar triangles is 3SUM-hard on the real RAM. Given a set $S$ of $n$ integers, one can decide whether some $a,b,c\in S$ satisfy $a+b+c=0$ by computing a constant number of union areas, each for $O(n)$ triangles, with $O(n\log n)$ additional time.

## Proof sketch

In the reduction of Gajentaan and Overmars, take $A=B=S$ and $C=-S$ to obtain a three-set instance in linear time. Reduce this instance to triangle coverage, then answer each coverage query by computing a union area.

## Depends on

- [3SUM-hardness in computational geometry](gajentaan-overmars-3sum-hardness.md).
- [The triangle union area problem](triangle-union-area.md).

## Proof depends on

- [Reducing three-set 3SUM to triangle coverage](three-sum-to-triangle-coverage.md).
- [Reducing triangle coverage to triangle union area](triangle-coverage-to-union-area.md).

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), §3 (Theorems 3.1–3.2), §6 (Theorems 6.1, 6.2 and 6.5), and Figure 11.
