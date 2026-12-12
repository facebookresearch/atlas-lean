# Reducing three-set 3SUM to triangle coverage

Let $A,B,C$ be finite sets of integers of total size $n$. On the real RAM one can decide whether $a+b=c$ for some $(a,b,c)\in A\times B\times C$ using a constant number of triangle-coverage queries and $O(n\log n)$ additional time. Each query supplies $O(n)$ filled planar triangles and one further triangle, and asks whether their union contains that further triangle.

## Proof sketch

The first step in Gajentaan and Overmars is a linear-time reduction to *GeomBase*: deciding whether some nonhorizontal line passes through three of the given integer points on $y=0,1,2$. The reduction from *GeomBase* to strip coverage takes $O(n\log n)$ additional time. The final reduction, from strip coverage to triangle coverage, takes $O(n)$ additional time. Each step uses a constant number of instances of at most linear size.

## Depends on

- [Reductions with a constant number of linear-size instances](linear-size-oracle-reductions.md).

## Proof depends on

- The linear reduction from three-set 3SUM to *GeomBase* (Gajentaan and Overmars, Theorem 3.2).
- [Reducing three-line collinearity to strip coverage](geombase-to-strip-coverage.md).
- [Reducing strip coverage to triangle coverage](strip-coverage-to-triangle-coverage.md).

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), Definition 2.1, Theorems 3.2, 6.1 and 6.2, and Figure 11.
