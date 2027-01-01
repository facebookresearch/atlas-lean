# Output-sensitive convex hulls in dimension four and above

For each fixed dimension $d \ge 4$, what is the least worst-case running time, as a function of $n$ and $f$, of an algorithm that computes the convex hull of a set of $n$ points affinely spanning $\mathbb{R}^d$, where $f$ is the number of facets of the hull, its [output size](output-size-of-a-convex-hull-computation.md)?

The output size counts facets, not hull vertices, and, like the source, the question fixes no model of computation. The upper bounds below count real arithmetic operations and fixed-dimensional geometric predicates at unit cost. The dimension starts at four because in dimensions two and three time $O(n \log f)$ is achieved, and in the plane this is worst-case optimal in the algebraic computation tree model. For points in general position time $O((n + f) \log^{d-2} f)$ is achieved in dimensions four and five, computing a triangulation of the boundary of the hull, whose number of simplices is then of the order of $f$ (Chan, Snoeyink and Yap for $d = 4$; Amato and Ramos for $d = 4, 5$; Seidel, Sections 26.3 and 26.4), and in every fixed dimension the known upper bounds include [Chan's](chan-s-output-sensitive-hull-algorithm-in-fixed-dimension.md).

## Depends on

- [Output size of a convex hull computation](output-size-of-a-convex-hull-computation.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 15 asks about the gap between the lower and upper bounds; see Chan, Section 1, and Seidel, Sections 26.3 and 26.4. TOPP 15 gives the lower bound $\Omega(n \log f + f)$ for a hull with $f$ facets and names no model of computation for it (Partial and Related Results); Chan names the same lower bound and says that for $d > 4$ the upper bounds known at the time are far above it (Section 1). In fixed dimension, Swart's gift-wrapping algorithm takes $O(nf)$ time, and Seidel's beneath-beyond algorithm takes $O(n^2 + f \log n)$ time (Chan, Section 1).

## Sources

- [The Open Problems Project, problem 15](https://topp.openproblem.net/p15), source file `Problems/P.000015` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- T. M. Chan, "Output-sensitive results on convex hulls, extreme points, and related problems", *Discrete & Computational Geometry* 16 (1996), 369–387, doi:[10.1007/BF02712874](https://doi.org/10.1007/BF02712874); author version at <https://tmc.web.engr.illinois.edu/convj.pdf>: Section 1.
- R. Seidel, "Convex hull computations", Chapter 26 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap26.pdf>: Section 26.3 (the sizes of the descriptions) and Section 26.4 (the cases $d = 2, 3, 4, 5$).
