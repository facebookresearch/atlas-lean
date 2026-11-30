# Steiner–Lehmus theorem

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $B'$ be the point where the internal bisector of the angle at $B$ meets the segment $CA$, and $C'$ the point where the internal bisector of the angle at $C$ meets the segment $AB$. If

$$
|BB'| = |CC'|,
$$

then $|AB| = |AC|$: a triangle with two internal angle bisectors of equal length, each measured from its vertex to the opposite side, is isosceles.

The converse, that the two bisectors of an isosceles triangle with $|AB| = |AC|$ have equal length, holds by symmetry. The statement concerns internal bisectors only.

## Proof sketch

The source only notes that the bisector lengths have simple algebraic expressions in the side lengths whose difference factors with one positive factor. The standard expressions come from the angle bisector theorem and Stewart's theorem (Mathlib, listed in the [triangle geometry reading guide](reading-guide.md)): $|BB'|^2 = ac \left(1 - b^2/(a + c)^2\right)$ and $|CC'|^2 = ab \left(1 - c^2/(a + b)^2\right)$, and $|CC'|^2 - |BB'|^2$ is $b - c$ times a positive quantity.

## Depends on

None among the graph's pages: the statement uses only internal angle bisectors and distances, defined in its opening.

## Proof depends on

- [Angle bisector theorem](angle-bisector-theorem/angle-bisector-theorem.md)

## Sources

- Wikipedia, *Steiner–Lehmus theorem*, revision 1383976954, https://en.wikipedia.org/w/index.php?title=Steiner%E2%80%93Lehmus_theorem&oldid=1383976954.
