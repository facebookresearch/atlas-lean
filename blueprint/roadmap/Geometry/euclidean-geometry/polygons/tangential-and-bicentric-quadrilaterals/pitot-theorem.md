# Pitot's theorem and its converse

Call a quadrilateral $ABCD$ of the Euclidean plane *convex* if its diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both. A circle with center $I$ and radius $r > 0$ is *inscribed* in a convex quadrilateral $ABCD$ if, for each side, the distance from $I$ to the line of the side is $r$ and the foot of the perpendicular from $I$ to that line lies on the closed side. A convex quadrilateral $ABCD$ has an inscribed circle if and only if

$$|AB| + |CD| = |BC| + |DA| .$$

The forward implication is Pitot's theorem: the two tangent segments from each vertex to the circle are equal, and each pair of opposite sides is made of one tangent segment from each vertex. Convexity is part of the hypothesis of the converse.

Proof sketch of the converse: the bisectors of the angles at $B$ and $C$ meet at the center of a circle tangent to $AB$, $BC$ and $CD$; if $DA$ were not tangent, the tangent from $A$ meets the line $CD$ at a point $E \ne D$, Pitot's theorem for $ABCE$ and the hypothesis give $|ED| = \bigl||EA| - |DA|\bigr|$, so $A$, $D$, $E$ would be collinear and, as $A$ is not on the line $CD$, $E = D$.

## Expansion

Statement prerequisites:

None among the pages; convexity and inscribed circles are defined in the statement.

Proof prerequisites:

None among the pages; the forward direction uses the equal tangent segments from a point to a circle, which Mathlib proves, and the converse the construction in the proof sketch.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Theorem 8.3.1 (a convex quadrilateral $ABCD$ admits an inscribed circle if and only if $AB + CD = BC + DA$).
- P. Yiu, *Euclidean Geometry*, lecture notes, Florida Atlantic University, PDF dated 2001, archived at <https://web.archive.org/web/20161231155719/http://math.fau.edu/Yiu/EuclideanGeometryNotes.pdf>, Theorem 10.3.1 (a quadrilateral is circumscriptible if and only if the two pairs of opposite sides have equal total lengths, with proofs of both directions).
- *Pitot theorem*, Wikipedia, https://en.wikipedia.org/wiki/Pitot_theorem, sections "Statement and converse" and "Proof idea".
- *Tangential quadrilateral*, Wikipedia, https://en.wikipedia.org/wiki/Tangential_quadrilateral, section "Characterizations".
