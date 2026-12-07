# Projection argument for vertexical families

This page concerns families of differential inclusions on open hypercubes of every dimension that behave well under projection near the faces of the hypercube. It asks what must be checked near the origin and near the faces away from the origin to know that trajectories stay away from the whole boundary.

**Setting.** For a finite species set $S$ (a finite nonempty set of positive integers), consider differential inclusions on the open hypercube $(0,1)^S$. Each one assigns to every point a set of allowed velocities, and its trajectories are the curves whose velocities lie in these sets. Closures are taken in the closed hypercube $[0,1]^S$, whose boundary is $\partial[0,1]^S$. For a subset $V$ of the boundary, a differential inclusion is *persistent relative to $V$* if the closure of every trajectory is disjoint from the closure $\overline V$ of $V$. It is *repelled by $V$* if for every open $O_1 \supseteq \overline V$ there is an open $O_2 \subseteq O_1$ with $\overline V \subseteq O_2$ such that every trajectory starting outside $O_1$ never enters $O_2$ (being repelled by $V$ implies being persistent relative to $V$). The *origin* is the vertex $0$ of $[0,1]^S$, and the *faces opposite to the origin* are the faces of $[0,1]^S$ that do not contain the origin. For $U \subseteq S$, the projection to the $U$ coordinates forgets the coordinates outside $U$.

A family of differential inclusions on hypercubes assigns to each finite species set $S$ a set of differential inclusions on $(0,1)^S$, its members on $(0,1)^S$. The family is *vertexical* if the following holds. For each member $X$ on $(0,1)^S$, each proper nonempty $U \subseteq S$ and each face $F$ of $[0,1]^S$ along which exactly the coordinates outside $U$ vary, there is $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0,\varepsilon_0)$ some member $Y$ on $(0,1)^U$ has a property. The property is that for every trajectory of $X$ staying in the $\varepsilon$-block of $F$, its projection to the $U$ coordinates is a trajectory of $Y$ after an order-preserving continuous change of time. Here the $\varepsilon$-block of $F$ is the set of points within $\varepsilon$, in the $U$ coordinates, of the shrunken face $(1-2\varepsilon)F$, which is the set of points of $F$ at distance at least $\varepsilon$ from the boundary of $F$.

**Theorem.** For a vertexical family of differential inclusions on hypercubes, if every member is persistent relative to the union of faces opposite to the origin and repelled by the origin, then every member is persistent relative to the whole boundary.

## Depends on

None.

## Proof depends on

None.

## Expansion

Near a boundary face of the hypercube where some coordinates are small, the dynamics of the remaining coordinates is given, up to a change of time, by a member of the family that lives in a lower-dimensional hypercube. Persistence can therefore be proved by induction on the number of species, with the only genuinely new input at each step being the behaviour near the corners (vertices) of the hypercube.

## Sources

- Manoj Gopalkrishnan, Ezra Miller and Anne Shiu, "A Projection Argument for Differential Inclusions, with Applications to Persistence of Mass-Action Kinetics", Symmetry, Integrability and Geometry: Methods and Applications 9 (2013), 025, <https://doi.org/10.3842/sigma.2013.025>; numbering as in arXiv:1208.0874: Corollary 3.18.
