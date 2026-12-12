# In-place convex hull of a simple polygonal chain

Let $A[1..n]$ be an array holding the $n$ vertices of a simple polygonal chain, open or closed (a [simple polygon](../../polygons-and-triangulations/simple-polygons.md)),
in order along the chain. An *in-place* convex-hull algorithm for $A$ rearranges the points within $A$, so that the resulting
array is a permutation of the input, and outputs a number $h$ such that $A[1], \dots, A[h]$ are the vertices of the
[convex hull](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) of the points, in order along its
boundary. Its *extra space* is the storage it uses beyond the array $A$; the array itself is not charged.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)

## Sources

- [The Open Problems Project, problem 36](https://topp.openproblem.net/p36), source file `Problems/P.000036` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("given the $n$ points in order along the chain in an array $A$, the algorithm must re-arrange the
  points inplace in the array and output a number $h$ so that the first $h$ elements in the resulting array are the points
  on the convex hull in order"; "minimize the extra storage past the array $A$").
- H. Brönnimann and T. M. Chan, "Space-efficient algorithms for computing the convex hull of a simple polygonal line in linear time", *Comput. Geom.* 34 (2006), 75–82, <https://doi.org/10.1016/j.comgeo.2005.11.005>, read in the authors' conference version <https://tmc.web.engr.illinois.edu/deque_latin.pdf>: Sec. 1, pp. 1–2 (an algorithm is space-efficient "if its implementation requires little or no extra memory beyond
  that which is needed to store the input"; for in-place hulls of point sets, the output "merely consists of a permutation
  of the input (encoded in the input array itself), and the number of points on the hull"), and Sec. 2.2, p. 5 (the
  closed-chain algorithm "produces a permutation of the input and an index $h$ such that $A[1]..A[h]$ form a convex
  polygon").
