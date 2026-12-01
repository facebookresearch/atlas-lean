# Mohr–Mascheroni theorem

For every finite point set $S\subset\mathbb R^2$ containing at least two distinct points, its [straightedge-and-compass and compass-only closures](straightedge-and-compass-closure.md) agree:

$$
C(S)=M(S).
$$

Thus every point obtainable by a finite straightedge-and-compass construction is obtainable using the compass alone. A line is represented by two distinct constructed points; the theorem does not say that a compass draws a straight line. Circles have a constructed center and pass through a constructed point. Distance transfer can itself be achieved with a collapsing compass, so preserving the opening when moving the instrument is not an additional assumption. The assertion gives a finite construction for each target, not a uniform bound on the number of compass steps over all configurations.

## Proof sketch

The constructive proof supplies compass-only simulations of the two operations involving lines: intersecting two nonparallel lines represented by pairs of points, and intersecting a line with a circle. Reflection, segment extension and inversion provide the intermediate constructions; each is implemented with circle intersections. Induction on the original finite construction then gives the inclusion $C(S)\subseteq M(S)$, and the reverse inclusion follows from the permitted operations.

## Depends on

- [Straightedge-and-compass point constructions](straightedge-and-compass-closure.md).

## Proof depends on

None beyond the statement prerequisite.

## Sources

- [Mohr–Mascheroni theorem](https://en.wikipedia.org/wiki/Mohr%E2%80%93Mascheroni_theorem), “Constructive proof”, including “Outline” and “Compass equivalence theorem (circle translation)”. The historical theorem is due to Georg Mohr (1672) and independently Lorenzo Mascheroni (1797).
