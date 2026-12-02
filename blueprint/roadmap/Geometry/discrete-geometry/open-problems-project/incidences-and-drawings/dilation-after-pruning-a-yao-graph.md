# Dilation after pruning a Yao graph

**Question as posed (TOPP 70).** At each planar site, divide the directions into $k$ equal cones and direct an edge to a nearest site in each nonempty cone. At each receiver keep only the shortest incoming edge from each cone, then forget orientations. For which cone counts does a constant $t$, independent of the point set, bound all resulting shortest-path lengths by $t$ times the corresponding straight-line distances?

**Published result.** There is no such uniform stretch bound for any fixed odd number of cones at least three; this does not extend to every even cone count.

## Depends on

- [Geometric spanner](../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Fix the cone orientation, boundary and tie conventions before constructing both rounds of edges. Distinguish a bound for specified values of $k$ from one uniform in the number of cones.

## Sources

- [The Open Problems Project, problem 70](https://topp.openproblem.net/p70).
- [Odd Yao-Yao Graphs are Not Spanners](https://doi.org/10.4230/LIPIcs.SoCG.2018.49).
