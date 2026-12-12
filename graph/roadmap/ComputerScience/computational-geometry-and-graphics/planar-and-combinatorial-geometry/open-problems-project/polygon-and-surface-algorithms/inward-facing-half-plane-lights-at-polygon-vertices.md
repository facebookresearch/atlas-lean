# Inward-facing half-plane lights at polygon vertices

**Question as posed (TOPP 23).** For a simple polygon $P$ with $n$ vertices, put at most one floodlight of aperture $\pi$ at each vertex. Each light is aimed so its half-plane points locally into $P$. What is the least $f(n)$ such that every $n$-vertex polygon can be fully lit this way, and in particular what is the asymptotic fraction $f(n)/n$?

**Published bound.** For inward-facing lights aligned with an incident edge, a special case of the lights allowed in the question, Speckmann and Tóth show that $\lfloor(2n-c)/3\rfloor$ vertex $\pi$-guards suffice, where $c$ is the number of convex vertices. This is an upper bound, not an exact formula for the worst-case number in the question.

Related Atlas material: [Chvátal's art gallery theorem](../../polygons-and-triangulations/part-01/chvatal-s-art-gallery-theorem.md).

## Depends on

- [Simple polygons](../../polygons-and-triangulations/part-03/simple-polygons.md)

A point is visible from a light only along a segment contained in the polygon and inside the light’s chosen half-plane.

## Proof depends on

The question does not assume an answer.

## Expansion

Include both visibility inside the polygon and the restriction on orientation: a half-plane with arbitrary orientation is a different light.

## Sources

- [The Open Problems Project, problem 23](https://topp.openproblem.net/p23).
- Speckmann and Tóth, [Allocating vertex $\pi$-guards in simple polygons via pseudo-triangulations](https://doi.org/10.1007/s00454-004-1091-9).
