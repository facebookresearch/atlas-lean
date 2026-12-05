# Steiner–Lehmus theorem

Let $A$, $B$, $C$ be affinely independent points of a real Euclidean affine space, of any dimension, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $B'$ be a point strictly between $A$ and $C$ with $\angle A B B' = \angle B' B C$, the foot of the internal bisector of the angle at $B$, and $C'$ a point strictly between $B$ and $A$ with $\angle B C C' = \angle C' C A$, the foot of the internal bisector of the angle at $C$. Then

$$
|BB'| = |CC'| \quad\text{if and only if}\quad |AB| = |AC|:
$$

two internal angle bisectors of a triangle, each measured from its vertex to the opposite side, have equal lengths exactly when the triangle is isosceles at the third vertex.

## Remarks

The sources state the theorem for a triangle in the Euclidean plane; three affinely independent points of any real Euclidean affine space span such a plane. The direction from equal bisectors to equal sides is the statement Lehmus asked to have proved, in a letter of 1840, and for which Steiner published a proof in 1844; the other direction holds by symmetry. The statement concerns internal bisectors only.

## Proof sketch

Oláh-Gál and Sándor survey trigonometric proofs, and Kedlaya poses the proof by Stewart's formula as an exercise (§7.9, Problem 2); the Wikipedia article only notes that the bisector lengths have simple algebraic expressions in the side lengths whose difference factors with one positive factor. The standard expressions come from the [angle bisector theorem](angle-bisector-theorem/angle-bisector-theorem.md) and Stewart's theorem (Mathlib, listed in the [triangle geometry reading guide](reading-guide.md)): $|BB'|^2 = ac \left(1 - b^2/(a + c)^2\right)$ and $|CC'|^2 = ab \left(1 - c^2/(a + b)^2\right)$, and $|CC'|^2 - |BB'|^2$ is $b - c$ times a positive quantity.

## Sources

- Jakob Steiner, *Journal für die reine und angewandte Mathematik* 28 (1844), 375–379; *Gesammelte Werke* II (1882), 323–326.
- Róbert Oláh-Gál and József Sándor, On trigonometric proofs of the Steiner–Lehmus theorem, *Forum Geometricorum* 9 (2009), 155–160, §1 and §2, https://web.archive.org/web/20221225180832/https://forumgeom.fau.edu/FG2009volume9/FG200914.pdf.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, §7.9, Problem 2, p. 64, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Wikipedia, *Steiner–Lehmus theorem*, revision 1383976954, https://en.wikipedia.org/w/index.php?title=Steiner%E2%80%93Lehmus_theorem&oldid=1383976954.
