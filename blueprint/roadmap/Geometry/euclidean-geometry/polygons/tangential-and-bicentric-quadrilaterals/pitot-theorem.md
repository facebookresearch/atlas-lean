# Pitot's theorem and its converse

Call a quadrilateral $ABCD$ of the Euclidean plane *convex* if its diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both. A circle with center $I$ and radius $r > 0$ is *inscribed* in a convex quadrilateral $ABCD$ if, for each side, the distance from $I$ to the line of the side is $r$ and the foot of the perpendicular from $I$ to that line lies on the closed side. A convex quadrilateral $ABCD$ has an inscribed circle if and only if

$$|AB| + |CD| = |BC| + |DA| .$$

The forward implication is Pitot's theorem: the two tangent segments from each vertex to the circle are equal, and each pair of opposite sides is made of one tangent segment from each vertex. The converse is due to Steiner; convexity is part of its hypothesis.

Proof sketch of the converse: the bisectors of the angles at $B$ and $C$ meet at the center of a circle tangent to $AB$, $BC$ and $CD$; if $DA$ were not tangent, the tangent from $A$ meets the line $CD$ at a point $E \ne D$, Pitot's theorem for $ABCE$ and the hypothesis give $|ED| = \bigl||EA| - |DA|\bigr|$, so $A$, $D$, $E$ would be collinear and, as $A$ is not on the line $CD$, $E = D$.

## Depends on

None among the pages; convexity and inscribed circles are defined in the statement.

## Proof depends on

None among the pages; the forward direction uses the equal tangent segments from a point to a circle, which Mathlib proves, and the converse the construction in the proof sketch.

## Sources

- *Pitot theorem*, Wikipedia, https://en.wikipedia.org/wiki/Pitot_theorem, sections "Statement and converse", "Proof idea" and "History".
- *Tangential quadrilateral*, Wikipedia, https://en.wikipedia.org/wiki/Tangential_quadrilateral, section "Characterizations".
