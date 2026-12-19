# Output size of a convex hull computation

Fix a dimension $d \ge 2$, and let $P$ be a set of $n$ points of $\mathbb{R}^d$ whose convex hull $\operatorname{conv}(P)$ is a $d$-dimensional [convex polytope](../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md). The *convex hull problem* asks for a description of $\operatorname{conv}(P)$ that lists its facets, the [faces](../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md) of dimension $d - 1$, each given by its defining linear inequality. The *output size* of the problem is the number $f$ of facets of $\operatorname{conv}(P)$, not its number of vertices, and an algorithm is *output-sensitive* when its running time is bounded in terms of both $n$ and $f$.

The two counts can differ greatly: $\operatorname{conv}(P)$ has at most $n$ vertices, while its number of facets can be of order $n^{\lfloor d/2 \rfloor}$ for fixed $d$, which exceeds $n$ when $d \ge 4$.

## Depends on

- [Convex polytope](../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md)
- [Face of a convex polytope](../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md)

## Related topics

- [Upper bound theorem (McMullen)](../../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md): the largest number of faces of each dimension of a $d$-polytope with $n$ vertices.
- [Chan's output-sensitive convex hull algorithm](../../convex-hull-algorithms/chan-s-output-sensitive-convex-hull-algorithm.md): the planar case, where the output size is the number of hull vertices.

## Sources

- R. Seidel, "Convex hull computations", Chapter 26 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap26.pdf>: Section 26.1 (the generic convex hull problem and the facet description of a polytope, its facets specified by their defining linear inequalities) and Section 26.3 (for $n$ points whose hull is a $d$-polytope with $m$ facets, $m \le \mu(d, n)$, which is $\Theta(n^{\lfloor d/2 \rfloor})$ for fixed $d$, the bound being tight; the number of facets as the output size).
- [The Open Problems Project, problem 15](https://topp.openproblem.net/p15), source file `Problems/P.000015` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Partial and Related Results ("for $f$ facets (the output size)").
