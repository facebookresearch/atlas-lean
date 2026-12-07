# Two-color avoidance of a fixed equilateral triangle

For every $L>0$, the Euclidean plane has a two-coloring in which no equilateral triangle of side length $L$ has all three vertices the same color. The coloring may depend on $L$. This avoids congruent copies of the fixed equilateral triangle, not equilateral triangles at arbitrary scales.

## Depends on

- [Equilateral triangle with given side](../../part-01/equilateral-triangles-in-planar-point-sets/is-equilateral-triangle.md), in dimension two.

## Proof depends on

The proof uses the $60^\circ$ angles and the altitude of an equilateral triangle, the bounds on a segment's vertical projection, and the spacing of alternate half-open intervals. The needed bounds are given below.

## Proof

Put $h=\sqrt{3}L/2$, the altitude. Color the horizontal strip $kh\le y<(k+1)h$ by the parity of $k$ for each integer $k$. These half-open strips partition the whole plane, including all boundary lines.

The three unoriented side directions of an equilateral triangle are spaced by $60^\circ$ modulo $180^\circ$. One is within $30^\circ$ of vertical, so the vertical span of the vertices is at least $L\cos(30^\circ)=h$. It is at most $L$, since the highest and lowest vertices differ in height by at most their distance. Therefore no one strip, within which every height difference is strictly less than $h$, contains all three vertices.

Any two points in distinct strips of the same color have height difference strictly greater than $h$: the strip indices differ by at least two, and the upper boundary of the lower strip is excluded. If three same-colored strips were occupied, the total span would be more than $2h>L$. If exactly two were occupied, one would contain a single vertex and the other two vertices. The midpoint of those two vertices is still in their half-open strip. Its height differs from the single vertex's by more than $h$, but its distance from that vertex is the altitude $h$. This is impossible, so the coloring avoids a monochromatic copy.

## Sources

- Ron Graham, [*Open Problems in Euclidean Ramsey Theory*](https://mathweb.ucsd.edu/~ronspubs/04_04_openproblems.pdf), *Geocombinatorics* XIII(4), 165–177 (2004), printed p. 3 (PDF p. 3), the paragraph between Conjectures 2 and 3. This paragraph gives the alternating half-open strips of altitude width; the argument above verifies the construction, including its boundaries.
