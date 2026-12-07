# Minimum-vertex curve simplification

**Question as posed (TOPP 24).** Given a polygonal curve with $n$ vertices, a tolerance $\varepsilon$, and a fixed error criterion, find the fewest original vertices (endpoints included) whose induced polygonal curve approximates the input within $\varepsilon$. Can this be done in time nearly linear in $n$?

Related Atlas material: [Fréchet distance of curves](../../../proximity-and-geometric-algorithms/curve-similarity/part-02/frechet-distance-of-curves.md).

## Depends on

A polygonal curve is an ordered chain of straight segments. The approximating curve must retain a subsequence of the input vertices and satisfy the prescribed error criterion.

## Proof depends on

The question does not assume an answer.

## Expansion

Specify the error metric and whether it is measured per shortcut or on the whole curve. Optimize over subsequences of the input vertices, not arbitrary new vertices.

## Sources

- [The Open Problems Project, problem 24](https://topp.openproblem.net/p24).
