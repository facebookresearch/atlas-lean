# The closure of an arbitrary set of plane points as a union over finite subsets

Let $S \subseteq \mathbb{R}^2$ be an arbitrary, possibly infinite, set of points, and let $C(S)$ be its [straightedge-and-compass closure](arbitrary-set-straightedge-and-compass-closure.md).

1. $C(S)$ is [closed under the straightedge-and-compass marking rules](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md). So it is the least closed set that contains $S$.
2. If $S$ has at least two points, then

$$
C(S) = \bigcup \{C(S_0) : S_0 \subseteq S \text{ finite},\ |S_0| \ge 2\}.
$$

3. If $S$ has at most one point, then $C(S) = S$.

By item 2, if $S$ has at least two points, a point is in $C(S)$ exactly when it can be [constructed in finitely many steps](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/straightedge-and-compass-closure.md) from finitely many points of $S$.

## Depends on

- [Straightedge-and-compass closure of an arbitrary set of plane points](arbitrary-set-straightedge-and-compass-closure.md)
- [Is Straightedge And Compass Closed](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md)
- [Straightedge-and-compass point constructions](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/straightedge-and-compass-closure.md)

## Proof depends on

- [Closure under finitary rules is a union of closures of finite subsets](../../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/closure-under-finitary-rules.md), for items 1 and 2, with $m=2$
- [Constructible points as the least closed set](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/mem-constructible-points-iff-and-inducti.md)

## Expansion

The general step, for closure under rules with finitely many premises, has [its own page](../../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/closure-under-finitary-rules.md). What is left is the Lean proof, in which each marking rule is a rule with at most four points as premises.

## Sources

- Joseph Lipman, *Notes and Exercises on Constructibility*, Purdue MA 553, Fall 2009, PDF dated 9 November 2009, <https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf>, p. 2, opening definition, for constructibility from an arbitrary subset of $\mathbb C$. The notes refer to construction axioms given in class and do not list them; the marking rules used here are those of [the page on closed sets](../../../../Geometry/euclidean-geometry/foundations-and-constructions/straightedge-and-compass-constructions/is-straightedge-and-compass-closed.md).

The main result is derived here.
