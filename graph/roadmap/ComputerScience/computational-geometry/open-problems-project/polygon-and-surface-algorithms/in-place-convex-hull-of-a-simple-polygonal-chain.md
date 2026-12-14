# In-place convex hull of a simple polygonal chain

Let $A[1..n]$ be an array holding the $n \ge 3$ vertices of a simple polygonal chain, not all on one line, in order along the
chain. The chain is either open, that is, a [simple](../../../../Combinatorics/not-yet-classified/polygonal-drawing/is-simple.md)
[polygonal line](../../../../Combinatorics/not-yet-classified/polygonal-drawing/polygonal-line.md) whose knots are the
vertices, or closed, that is, a [simple polygon](../../polygons-and-triangulations/simple-polygons.md). An *in-place*
convex-hull algorithm for $A$ rearranges the points within $A$, so that the resulting array is a permutation of the input, and
outputs a number $h$ such that $A[1], \dots, A[h]$ are the vertices of the
[convex hull](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) of the points, in order along its
boundary, in either direction. Its *extra space* is the number of memory words it uses beyond the array $A$, where a word holds
one point or an index into $A$; the array itself is not charged.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Polygonal line](../../../../Combinatorics/not-yet-classified/polygonal-drawing/polygonal-line.md)
- [Is Simple](../../../../Combinatorics/not-yet-classified/polygonal-drawing/is-simple.md)

## Sources

- [The Open Problems Project, problem 36](https://topp.openproblem.net/p36), source file `Problems/P.000036` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("given the $n$ points in order along the chain in an array $A$, the algorithm must re-arrange the
  points inplace in the array and output a number $h$ so that the first $h$ elements in the resulting array are the points
  on the convex hull in order"; "minimize the extra storage past the array $A$").
- H. Brönnimann and T. M. Chan, "Space-efficient algorithms for computing the convex hull of a simple polygonal line in linear time", *Computational Geometry* 34(2) (2006), 75–82, <https://doi.org/10.1016/j.comgeo.2005.11.005>, and its conference version in *Proceedings of the 6th Latin American Symposium on Theoretical Informatics (LATIN 2004)*, Lecture Notes in Computer Science 2976, 162–171, as listed in the bibliography of the Open Problems Project entry. The page numbers below are those of the authors' version at <https://tmc.web.engr.illinois.edu/deque_latin.pdf>, which was read: Sec. 1, pp. 1–2 (an algorithm is space-efficient "if its implementation requires little or no extra memory beyond
  that which is needed to store the input"; for in-place hulls of point sets, the output "merely consists of a permutation
  of the input (encoded in the input array itself), and the number of points on the hull"), Sec. 2.2, p. 5 (the
  closed-chain algorithm "produces a permutation of the input and an index $h$ such that $A[1]..A[h]$ form a convex
  polygon"), and Sec. 3.2, p. 7 (the unit of extra space: "we store the first few and last few elements in two separate
  small deques", whose sizes "are kept between 0 and 2s" for blocks of size $s = 4\lceil\log_2 n\rceil$, and "The extra space used is O(log n), for the two small deques", with a refinement in which "all pointers can be packed into a single word, and pointer manipulations can be done in O(1) RAM operations by table lookup").
