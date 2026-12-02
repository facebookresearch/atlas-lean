# Minimum-vertex curve simplification

**Question as posed (TOPP 24).** Given a polygonal curve with $n$ vertices, a tolerance $\varepsilon$, and a fixed error criterion, find the fewest original vertices (endpoints included) whose induced polygonal curve approximates the input within $\varepsilon$. Can this be done in time nearly linear in $n$?

## Depends on

- [Polygonal curve (the definition preceding the Fréchet metric)](../../curve-similarity/frechet-distance-of-curves.md)

The candidate must retain a subsequence of the given vertices. The error criterion is a parameter, not necessarily the Fréchet distance.

## Proof depends on

The question does not assume an answer.

## Expansion

Specify the error metric and whether it is measured per shortcut or on the whole curve. Optimize over subsequences of the input vertices, not arbitrary new vertices.

## Sources

- [The Open Problems Project, problem 24](https://topp.openproblem.net/p24).
