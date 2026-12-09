# Anne's theorem

Call a quadrilateral $ABCD$ of the Euclidean plane $\mathbb{R}^2$ *convex* if its diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both. Let $ABCD$ be a convex quadrilateral, let $M$ and $N$ be the midpoints of $AC$ and $BD$, and write $[UVW]$ for the area of triangle $UVW$, the absolute value of its oriented area, which is $0$ when $U, V, W$ are collinear. A point $P$ of the closed quadrilateral region (the convex hull of $A, B, C, D$) satisfies

$$[PAB] + [PCD] = [PBC] + [PDA]$$

if and only if $M = N$ or $P$ lies in the affine span of $M$ and $N$, which is the line $MN$ when $M \ne N$.

## Remarks

Dergiades and Christodoulou (Lemma 1) state the theorem for a quadrilateral $ABCD$ with $M$ and $N$ the midpoints of its diagonals $AC$ and $BD$, with signed areas: a point $O$ satisfies $(OAB) + (OCD) = (OBC) + (ODA)$ if and only if it lies on the Newton line $MN$. In a convex quadrilateral the four triangles $PAB$, $PBC$, $PCD$, $PDA$ have the orientation of $ABCD$, or are degenerate, for every point $P$ of the closed region, so there the signed and the unsigned forms of the equation agree.

The midpoints $M$ and $N$ coincide exactly when $ABCD$ is a parallelogram. For a convex quadrilateral that is not a parallelogram, a point $P$ of the closed region satisfies the equation if and only if $P$ lies on the line $MN$. Equivalently, the two sums are each half the area of $ABCD$ exactly on the line $MN$. For a parallelogram every point of the region satisfies the equation.

## Proof sketch

With $ABCD$ oriented counterclockwise, the signed form $f(P)$ of $[PAB] + [PCD] - [PBC] - [PDA]$ is affine in $P$ and equals the unsigned form on the closed region, where all four triangles have the orientation of $ABCD$ or are degenerate; $f$ vanishes at $M$ and $N$, and it is not identically zero unless $ABCD$ is a parallelogram, so its zero set is the line $MN$.

## Sources

- N. Dergiades and D. M. Christodoulou, The two incenters of an arbitrary convex quadrilateral, *Forum Geometricorum* 17 (2017) 245–254, Lemma 1 (a point $O$ satisfies $(OAB) + (OCD) = (OBC) + (ODA)$ for the signed areas if and only if it lies on the line through the midpoints of the diagonals; the proof reduces the equation to $(\vec{OA} + \vec{OC}) \times (\vec{OB} + \vec{OD}) = 0$).
- E. W. Weisstein, *Léon Anne's theorem*, MathWorld, <https://mathworld.wolfram.com/LeonAnnesTheorem.html> (after R. Honsberger, *More Mathematical Morsels*, 1991, pp. 174–175).
- *Newton line*, Wikipedia, https://en.wikipedia.org/wiki/Newton_line, section "Properties".
