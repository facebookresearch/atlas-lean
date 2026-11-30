# Mohr–Mascheroni theorem

For every finite point set $S\subset\mathbb R^2$ containing at least two distinct points, its [straightedge-and-compass closure](straightedge-and-compass-closure.md) and [compass-only closure](compass-only-point-constructions.md) agree:

$$
C(S)=M(S).
$$

Thus every point obtainable by a finite straightedge-and-compass construction is obtainable using the compass alone. A line is represented by two distinct constructed points; the theorem does not say that a compass draws a straight line. Circles have a constructed center and pass through a constructed point. Distance transfer can itself be achieved with a collapsing compass, so preserving the opening when moving the instrument is not an additional assumption. The assertion gives a finite construction for each target, not a uniform bound on the number of compass steps over all configurations.

## Proof sketch

The constructive proof supplies compass-only simulations of the two operations involving lines: intersecting two nonparallel lines represented by pairs of points, and intersecting a line with a circle. Reflection, segment doubling, midpoints, perpendicular feet and intersecting-chord identities provide the intermediate constructions; each construction is implemented with circle intersections. Induction on the original finite construction then gives the inclusion $C(S)\subseteq M(S)$, and the reverse inclusion follows from the permitted operations.

The distance-transfer compass used in the UCLA worksheet can be simulated with the collapsing compass by the compass-only construction presented as Algorithm CO by Toussaint. To transfer a positive length $|BC|$ to a marked center $A$, the case $A=B$ is immediate. Otherwise let $D,D'$ be the intersections of the circles centered at $A$ through $B$ and at $B$ through $A$. If $|AC|=|BC|$, the circle centered at $A$ through $C$ already suffices. In the remaining case the circles centered at $D$ and $D'$ through $C$ meet again at a point $E$, the reflection of $C$ in the perpendicular bisector of $AB$. That reflection exchanges $A$ and $B$, so $|AE|=|BC|$. The equality case also covers $C=D$ or $C=D'$, avoiding zero-radius circles.

For a circle tangent to the line through distinct marked points $A,B$, reflect its center $O$ in that line, using the circles centered at $A$ and $B$ through $O$. The reflected center $O'$ is twice the radius from $O$. Transfer the given radius to $O'$ as above; this new circle and the original one are tangent at the desired point, which their circle–circle intersection marks. Circle–circle tangencies are already permitted in $M(S)$.

## Depends on

- [Straightedge-and-compass point constructions](straightedge-and-compass-closure.md).
- [Compass-only point constructions](compass-only-point-constructions.md).

## Proof depends on

None beyond the statement prerequisites.

## Sources

- Anton Petrunin, [*Euclidean plane and its relatives: a minimalist introduction*](https://arxiv.org/abs/1302.1630v25), arXiv v25, July 7, 2025, Chapter 19 §F, Theorem 19.19 and the following reduction to line–line and line–circle intersections.
- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), arXiv v2, December 25, 2017; published in *Proceedings of the American Mathematical Society* 147 (2019), 91–102, §1, for the theorem and the representation of a line by two points.
- UCLA Math Circle, [*Mohr-Mascheroni Theorem*](https://circles.math.ucla.edu/circles/lib/data/Handout-275-319.pdf), October 16, 2011, Theorem 1 and tasks 1–9, for the constructive proof route with a distance-transfer compass. The worksheet states that a tangency point can be found by a sequence of basic steps, leaving the method as an exercise, and task 1 constructs the reflection in a line; the arguments above make the tangency case and the collapsing-compass convention explicit.
- Godfried Toussaint, *A new look at Euclid's second proposition*, *The Mathematical Intelligencer* 15(3) (1993), 12–23, p. 22, “Algorithm CO”, for the compass-only transfer of a distance by reflection in the perpendicular bisector, and for its singular case of a point equidistant from the two centers.
- Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), arXiv v1, May 31, 2018, §3, for the distinction between finite constructions and a uniform step bound.
