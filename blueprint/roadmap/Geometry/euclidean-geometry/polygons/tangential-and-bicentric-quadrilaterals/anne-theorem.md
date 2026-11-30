# Anne's theorem

Call a quadrilateral $ABCD$ of the Euclidean plane *convex* if its diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both. Let $ABCD$ be a convex quadrilateral that is not a parallelogram, so that the midpoints $M$ of $AC$ and $N$ of $BD$ are distinct, and write $[XYZ]$ for the area of triangle $XYZ$. A point $P$ of the closed quadrilateral region (the convex hull of $A, B, C, D$) satisfies

$$[PAB] + [PCD] = [PBC] + [PDA]$$

if and only if $P$ lies on the line $MN$, the Newton line of $ABCD$.

Equivalently, the two sums are each half the area of $ABCD$ exactly on the Newton line. For a parallelogram every point of the region satisfies the equation.

Proof sketch: with $ABCD$ oriented counterclockwise, the signed form $f(P)$ of $[PAB] + [PCD] - [PBC] - [PDA]$ is affine in $P$ and equals the unsigned form on the closed region, where all four triangles have the orientation of $ABCD$; $f$ vanishes at $M$ and $N$, and it is not identically zero unless $ABCD$ is a parallelogram, so its zero set is the line $MN$.

## Depends on

None among the pages; convexity and areas of triangles are defined in the statement.

## Proof depends on

None among the pages; the proof sketch above is a computation with signed areas.

## Sources

- N. Dergiades and D. M. Christodoulou, The two incenters of an arbitrary convex quadrilateral, *Forum Geometricorum* 17 (2017) 245–254, Lemma 1 (a point $O$ satisfies $(OAB) + (OCD) = (OBC) + (ODA)$ for the signed areas if and only if it lies on the line through the midpoints of the diagonals; the proof reduces the equation to $(\vec{OA} + \vec{OC}) \times (\vec{OB} + \vec{OD}) = 0$).
- E. W. Weisstein, *Léon Anne's theorem*, MathWorld, <https://mathworld.wolfram.com/LeonAnnesTheorem.html> (after R. Honsberger, *More Mathematical Morsels*, 1991, pp. 174–175).
- *Newton line*, Wikipedia, https://en.wikipedia.org/wiki/Newton_line, section "Properties".
