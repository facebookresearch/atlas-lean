# Circle of Apollonius

Let $V$ be a real inner product space, let $A \ne B$ be points of $V$ and let $k > 0$ with $k \ne 1$. Put

$$M = A + \frac{-k^2}{1 - k^2}\,(B - A), \qquad r = \frac{k\,|AB|}{|1 - k^2|}, \qquad u = \frac{k}{1 + k}, \qquad v = \frac{k}{k - 1},$$

and let $C = A + u\,(B - A)$ and $D = A + v\,(B - A)$ be the points of the line $AB$ at the parameters $u$ and $v$. Then:

1. $\{P \in V : |PA| = k\,|PB|\}$ is the sphere with center $M$ and radius $r$; its center is $M = \dfrac{A - k^2 B}{1 - k^2}$, and $r > 0$;
2. $0 < u < 1$, and $v < 0$ or $v > 1$, so that $C$ divides the segment $AB$ internally and $D$ externally; $|CA| = k\,|CB|$ and $|DA| = k\,|DB|$; and the midpoint of $C$ and $D$ is $M$ and $|CD| = 2r$, so that $C$ and $D$ are the ends of a diameter of the sphere;
3. at the ratio $1$, $\{P \in V : |PA| = |PB|\}$ is the perpendicular bisector of $A$ and $B$;
4. for every point $O$ with $|OA| = |OB|$, the center of the sphere through $A$ and $B$ with radius $|OA|$, one has $|OM|^2 = |OA|^2 + r^2$, and every point $Y$ with $|YM| = r$ and $|YO| = |OA|$ satisfies $\langle Y - M, Y - O \rangle = 0$.

## Remarks

The sources work in the Euclidean plane, for any two points $A$ and $B$ and a positive ratio $k \ne 1$: the locus of the points $P$ with $|PA| = k\,|PB|$ is a circle whose center lies on the line $AB$, the circle of Apollonius of $A$, $B$ and $k$, and in the degenerate case $k = 1$ the locus is the perpendicular bisector of $AB$ (Kedlaya, Theorem 6.5.1, and the remark after its proof). In the plane, items 1 and 2 say that it is the circle with center $\dfrac{A - k^2 B}{1 - k^2}$ and radius $\dfrac{k\,|AB|}{|1 - k^2|}$, and the circle with diameter $CD$, where $C$ and $D$ are the points of the line $AB$ dividing $AB$ internally and externally in the ratio $k : 1$.

As $k$ ranges over the positive reals other than $1$, these circles form one of the two orthogonal families of Apollonian circles of $A$ and $B$; the circles through both $A$ and $B$ form the other. Item 4 is the orthogonality: the radii of the two circles at a common point are perpendicular.

## Proof sketch

Squaring $|PA| = k|PB|$, dividing by $1 - k^2$ and completing the square gives the circle, as in Kedlaya's proof.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Theorem 6.5.1.
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §§58–60, pp. 38–40 (the ratio locus is the circle on the internal and external division points as diameter, with radius $k\,|AB|/|k^2 - 1|$; these circles form the coaxal system with limiting points $A$ and $B$) and §55, p. 37 (corollary: two given circles determine two coaxal systems, each circle of either system orthogonal to every circle of the other).
- *Circles of Apollonius*, Wikipedia, https://en.wikipedia.org/wiki/Circles_of_Apollonius, section "Apollonius' definition of a circle".
- *Apollonian circles*, Wikipedia, https://en.wikipedia.org/wiki/Apollonian_circles.
