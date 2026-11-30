# Straightedge-and-compass point constructions

Let $S$ be a finite set of points of $\mathbb R^2$ containing at least two distinct points. A finite straightedge-and-compass construction from $S$ starts with these marked points and repeatedly performs one of the following operations:

1. Draw the complete line through two distinct marked points.
2. Draw the circle centered at one marked point and passing through a different marked point.
3. Mark a point in the intersection of two previously drawn curves, provided that their intersection is nonempty and finite.

Here a curve is a line or a circle. Coincident lines or circles therefore do not allow arbitrary points to be marked; tangencies, which give a single intersection, are permitted. Either point of a two-point intersection can be marked. No other arbitrary-point or limiting operation is allowed. The compass in operation 2 need not preserve its opening when moved.

Write $C(S)$ for the set of points that can occur after finitely many such operations. A line is specified by two distinct constructed points; a circle is specified by its constructed center and a constructed point on it. The **compass-only closure** $M(S)$ is defined by the same rules with operation 1 omitted and only circles used in operation 3.

For the normalized initial set $U=\{(0,0),(1,0)\}$, these definitions distinguish the geometric procedure from the algebraic definition of a [constructible real number](../../../FieldTheory/galois-theory/gauss-wantzel-theorem-on-constructible-polygons/is-constructible.md).

## Depends on

None. The ambient plane, lines, circles and the permitted finite operations are specified above.

## Proof depends on

None; this page defines the construction model.

## Sources

- Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions.html), §8.1.3 “Constructible Numbers”, for finite straightedge-and-compass constructions and the line/circle intersection operations. Its distance-transfer compass convention agrees with the collapsing-compass convention by the compass equivalence theorem.
- Joseph Lipman, [*Notes and Exercises on Constructibility*](https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf), Purdue MA 553, Fall 2009, Corollary to Theorem 1 and Theorem 1′, for the algebraic correspondence. The notes take the axioms of a constructible collection from the lecture; the finite operational rules here are specified explicitly rather than quoted from those notes.
- [Mohr–Mascheroni theorem](https://en.wikipedia.org/wiki/Mohr%E2%80%93Mascheroni_theorem), “Constructive proof: Outline” and “Compass equivalence theorem (circle translation)”, for the elementary operations and the collapsing-compass convention.
