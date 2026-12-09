# Perimeter-halving gluing

Let $C$ be a compact convex planar region of positive area with smooth or polygonal boundary of perimeter $L$. Choose boundary points $x$ and $y$ so that both boundary arcs between them have length $L/2$. Write $\gamma_+,\gamma_-:[0,L/2]\to\partial C$ for the two arcs, each parameterized by arclength **from $x$ to $y$**, following the boundary in opposite directions.

The perimeter-halving gluing is the quotient of $C$ by the identifications $\gamma_+(t)\sim\gamma_-(t)$ at matching parameters $t$. Each of $x$ and $y$ represents its own class: they are not identified with one another. Equip the quotient with the intrinsic quotient length metric. Distances are infima of total Euclidean lengths of chains of paths in $C$, allowing zero-cost jumps between representatives of the same class.

The construction fixes the intrinsic metric for the chosen endpoints; it does not choose endpoints or compare volumes. When $C$ is a polygon, [the polygonal realization result](realizing-a-perimeter-halving-gluing-of-a-convex-polygon.md) applies.

## Sources

- [The Open Problems Project, problem 62](https://topp.openproblem.net/p62), Statement, for the perimeter-halving pairing in the open problem.
- E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Enumerating Foldings and Unfoldings between Polygons and Polytopes*](https://martindemaine.org/papers/Aleks_GC2002/), *Graphs and Combinatorics* **18** (2002), 93–104, §§2 and 3.1, for the length-preserving polygonal gluing and the perimeter-halving convention.
