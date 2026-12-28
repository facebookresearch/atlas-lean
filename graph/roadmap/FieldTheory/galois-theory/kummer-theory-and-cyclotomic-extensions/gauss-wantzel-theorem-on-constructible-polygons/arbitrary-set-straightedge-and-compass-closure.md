# Straightedge-and-compass closure of an arbitrary set of plane points

Let $S \subseteq \mathbb{R}^2$ be an arbitrary, possibly infinite, set of points in the real Euclidean plane (equivalently $S \subseteq \mathbb{C}$ under the identification $(x, y) \leftrightarrow x + i y$). The **straightedge-and-compass closure** $C(S)$ of $S$ is the intersection of all subsets $T \subseteq \mathbb{R}^2$ containing $S$ that are [closed under the straightedge-and-compass marking rules](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md):

$$
C(S) = \bigcap \{T \subseteq \mathbb{R}^2 : S \subseteq T \text{ and } T \text{ is straightedge-and-compass closed}\}.
$$

The whole plane is one of these sets $T$. If $S$ is finite and has at least two points, $C(S)$ is the set of points [constructible from $S$ in finitely many steps](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/straightedge-and-compass-closure.md), because that set is [the least closed set containing $S$](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/mem-constructible-points-iff-and-inducti.md). For arbitrary $S$ see [the closure of an arbitrary set as a union over finite subsets](closure-of-an-arbitrary-set-from-finite-subsets.md).

## Depends on

- [Is Straightedge And Compass Closed](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md)
- [Straightedge-and-compass point constructions](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/straightedge-and-compass-closure.md)

## Proof depends on

- [Constructible points as the least closed set](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/mem-constructible-points-iff-and-inducti.md)

## Expansion

A good expansion cites a source that states the marking rules for an arbitrary set of initial points, and compares the definition with it.

## Sources

- Joseph Lipman, *Notes and Exercises on Constructibility*, Purdue MA 553, Fall 2009, PDF dated 9 November 2009, <https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf>, p. 1, Corollary to Theorem 1, and p. 2, opening definition, for the least constructible collection containing an arbitrary subset of $\mathbb C$. The notes refer to construction axioms given in class and do not list them; the marking rules used here are those of [the page on closed sets](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md).
