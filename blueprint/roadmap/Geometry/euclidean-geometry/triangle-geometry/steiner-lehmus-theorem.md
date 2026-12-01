# Steiner–Lehmus theorem

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $B'$ be the point where the internal bisector of the angle at $B$ meets the segment $CA$, and $C'$ the point where the internal bisector of the angle at $C$ meets the segment $AB$. If

$$
|BB'| = |CC'|,
$$

then $|AB| = |AC|$: a triangle with two internal angle bisectors of equal length, each measured from its vertex to the opposite side, is isosceles.

The converse, that the two bisectors of an isosceles triangle with $|AB| = |AC|$ have equal length, holds by symmetry. The statement concerns internal bisectors only.

## Proof sketch

Oláh-Gál and Sándor survey trigonometric proofs, and Kedlaya poses the proof by Stewart's formula as an exercise (§7.9, Problem 2); the Wikipedia article only notes that the bisector lengths have simple algebraic expressions in the side lengths whose difference factors with one positive factor. The standard expressions come from the [angle bisector theorem](angle-bisector-theorem/angle-bisector-theorem.md) and Stewart's theorem (Mathlib, listed in the [triangle geometry reading guide](reading-guide.md)): $|BB'|^2 = ac \left(1 - b^2/(a + c)^2\right)$ and $|CC'|^2 = ab \left(1 - c^2/(a + b)^2\right)$, and $|CC'|^2 - |BB'|^2$ is $b - c$ times a positive quantity.

## Depends on

None among the graph's pages: the statement uses only distances, which it defines, and internal angle bisectors, which it names.

## Proof depends on

- [Angle bisector theorem](angle-bisector-theorem/angle-bisector-theorem.md)

## Sources

- Róbert Oláh-Gál and József Sándor, On trigonometric proofs of the Steiner–Lehmus theorem, *Forum Geometricorum* 9 (2009), 155–160, §1 and §2, https://web.archive.org/web/20221225180832/https://forumgeom.fau.edu/FG2009volume9/FG200914.pdf.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, §7.9, Problem 2, p. 64, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Wikipedia, *Steiner–Lehmus theorem*, revision 1383976954, https://en.wikipedia.org/w/index.php?title=Steiner%E2%80%93Lehmus_theorem&oldid=1383976954.
