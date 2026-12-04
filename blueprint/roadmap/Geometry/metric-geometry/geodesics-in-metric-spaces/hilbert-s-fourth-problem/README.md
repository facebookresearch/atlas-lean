# Hilbert's fourth problem: geometries in which straight lines are shortest

Hilbert's fourth problem asks for all geometries in which the straight line is the shortest connection between two points. In its standard modern reading, due to Hamel and Busemann, it asks for all Desarguesian spaces: metrics on open subsets of real projective space in which closed balls are compact, any two points are joined by a curve whose length is their distance, and the triangle inequality is strict for points that are not collinear, so that the geodesics are the projective lines. Such a space is either the whole projective space, with closed geodesics of equal length, or a convex open subset of affine space (Hamel, 1903, for smooth metrics; Busemann in general), and in dimension $2$ every such metric comes from a measure on the set of lines, the distance between two points being the measure of the lines that separate them (Pogorelov).

Hilbert states the problem through axioms: keep all the axioms of Euclidean geometry except the axiom on the congruence of triangles, and require instead that in every triangle the sum of two sides is greater than the third. He names Minkowski's geometry of a norm and his own geometry of 1895 on a convex domain as examples, and asks for the construction and systematic treatment of all the geometries possible here (Problem 4, pp. 449–451). The problem is a programme, and it has no single statement.

## Idea

In the Euclidean plane the segment is the shortest path between its endpoints. The same is true for many other ways of measuring length. Measure with a norm whose unit ball is an ellipse, or any other strictly convex body, instead of a disc: segments are still the shortest paths. For a unit ball with flat sides, such as a square, segments are still shortest, but they are no longer the only shortest paths, and two sides of a triangle can together equal the third; Hilbert's axiom excludes this. Or take the inside of an ellipse and measure by the logarithm of a cross-ratio with the two points where a line leaves the ellipse: segments are shortest, the boundary is infinitely far away, and one gets the hyperbolic plane. Hilbert noticed that the second recipe works for the inside of any convex curve.

How can all such distances be found? Busemann's answer is to count lines. Put a measure on the set of all lines of the plane and declare the length of a segment to be the measure of the set of lines that cross it. Lengths of segments add up along a line, and a broken path is crossed by every line that crosses the segment between its endpoints, so segments are shortest. The measure on the set of lines that is invariant under motions gives a multiple of the Euclidean distance; this is the Crofton formula. Pogorelov proved that in the plane there are no other examples.

## Statements

- [Hilbert's fourth problem](hilbert-s-fourth-problem.md)

## In Mathlib

- [In a normed space, distances add up along a segment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Affine/Convex.lean#L34 "Wbtw.dist_add_dist")
- [In a strictly convex space, distances add up only along segments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/StrictConvexBetween.lean#L91 "dist_add_dist_eq_iff")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 4, pp. 449–451. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- G. Hamel, *Über die Geometrieen, in denen die Geraden die Kürzesten sind*, Math. Ann. 57 (1903), 231–264.
- H. Busemann, *Problem IV: Desarguesian spaces*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 131–141.
- A. V. Pogorelov, *Hilbert's Fourth Problem*, translated by R. A. Silverman, V. H. Winston & Sons, Washington, D.C., 1979, for the solution in dimensions $2$ and $3$, and *A complete solution of Hilbert's fourth problem*, Soviet Math. Dokl. 14 (1973), 46–49, the note that announced it; the statement on dimension $2$ is given here as Section 5 of Papadopoulos's survey reports it.
- A. Papadopoulos, *Hilbert's fourth problem*, in *Handbook of Hilbert Geometry*, IRMA Lectures in Mathematics and Theoretical Physics 22, European Mathematical Society, 2014, pp. 391–431 (read in arXiv:1312.3172v1).
