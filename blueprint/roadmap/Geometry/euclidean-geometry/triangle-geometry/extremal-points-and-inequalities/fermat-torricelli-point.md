# The Fermat–Torricelli point

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. For a point $X$ of the plane let $f(X) = |XA| + |XB| + |XC|$.

If each angle of the triangle is less than $2\pi/3$, then $f$ has exactly one minimizer $F$ over the plane; it lies in the interior of the triangle and

$$
\angle AFB = \angle BFC = \angle CFA = \frac{2\pi}{3}.
$$

If instead $\angle BAC \ge 2\pi/3$, then $A$ is the only minimizer of $f$: $f(A) < f(X)$ for every point $X \ne A$. At most one angle can be at least $2\pi/3$, so the two cases cover every triangle up to renaming the vertices.

So the Fermat point is the geometric median of the three vertices. In the first case it is the first isogonic center, the common point of the lines joining each vertex to the apex of the equilateral triangle erected outward on the opposite side.

## Proof sketch

The source's proof rotates the triangle by $\pi/3$ about a vertex, so that $f(X)$ becomes the length of a broken line between two fixed points, and compares it with a straight segment by the triangle inequality. The concyclicity it uses for the angles at $F$ rests on the inscribed angle theorem and its converse, in Mathlib in oriented form, listed in the [triangle geometry reading guide](../reading-guide.md).

## Depends on

None among the graph's pages: the statement uses only distances and unoriented angles, defined in its opening.

## Proof depends on

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Wikipedia, *Fermat point*, revision 1362724695, sections on the construction, the location of the first isogonic center and the minimization property, https://en.wikipedia.org/w/index.php?title=Fermat_point&oldid=1362724695.
