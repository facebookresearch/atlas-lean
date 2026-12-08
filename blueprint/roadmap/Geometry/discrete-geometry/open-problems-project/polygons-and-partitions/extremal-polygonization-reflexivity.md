# Extremal polygonization reflexivity (TOPP 66)

For $n \ge 3$, call an $n$-point set $S$ in the plane admissible if it is the vertex set of a simple polygon. A polygonization of $S$ is such a polygon: it uses every point of $S$ and no additional vertices (no Steiner points). For a polygonization $P$, let $r(P)$ count the vertices at which the interior angle is strictly greater than $\pi$. In particular, an angle of $\pi$ does not count.

For admissible $S$ define $\rho(S) = \min_{P} r(P)$, where $P$ ranges over polygonizations of $S$. Define $\rho(n) = \max_S \rho(S)$, where $S$ ranges over admissible planar $n$-point sets. **Question as posed:** What is the exact value of $\rho(n)$? Admissibility requires the existence of a polygonization, not that no three points be collinear.

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)

## Proof depends on

The question does not assume an answer.

## Related result

- [A general-position upper bound for polygonization reflexivity](general-position-polygonization-reflexivity-bound.md) bounds the minimum on the subclass with no three points collinear; it does not give the exact maximum asked for here.

## Sources

- E. D. Demaine, J. S. B. Mitchell and J. O'Rourke, [The Open Problems Project, problem 66: Reflexivity of Point Sets](https://topp.openproblem.net/p66), Statement.
