# Minimum-vertex curve simplification

**Question as posed (TOPP 24).** Given a polygonal curve with $n$ vertices, a tolerance $\varepsilon$, and a fixed error criterion, find the fewest original vertices (endpoints included) whose induced polygonal curve approximates the input within $\varepsilon$. Can this be done in time nearly linear in $n$?

Related Atlas material: [Fréchet distance of curves](../../curve-similarity/frechet-distance-of-curves.md).

## Depends on

An input polyline, a subsequence of its vertices and a prescribed approximation criterion.

## Proof depends on

The question does not assume an answer.

## Expansion

Specify the error metric and whether it is measured per shortcut or on the whole curve. Optimize over subsequences of the input vertices, not arbitrary new vertices.

## Sources

- [The Open Problems Project, problem 24](https://topp.openproblem.net/p24).
