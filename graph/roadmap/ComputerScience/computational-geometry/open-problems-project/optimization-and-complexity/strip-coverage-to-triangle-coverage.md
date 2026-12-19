# Reducing strip coverage to triangle coverage

Let $R$ be an axis-parallel rectangle and let $n$ strips in the plane be given, each bounded by two parallel lines. On the real RAM one can decide whether the strips cover $R$ using a constant number of triangle-coverage queries and $O(n)$ additional time. Each query asks whether $O(n)$ filled triangles cover one specified triangle.

## Proof sketch

Split $R$ along a diagonal and test both triangles. For each target triangle, Gajentaan and Overmars truncate each strip outside the target to a rectangle and split that rectangle into two triangles. These triangles give the same coverage on the target as the original strips.

## Depends on

- [Reductions with a constant number of linear-size instances](linear-size-oracle-reductions.md).

## Proof depends on

None beyond the construction above.

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), §6.1, p. 174, Theorem 6.2 and its proof (the direction from strip coverage to triangle coverage).
