# Output-sensitive convex hulls in dimension four and above

For each fixed dimension $d \ge 4$, what is the least worst-case running time, as a function of $n$ and $f$, of an algorithm that computes the convex hull of a set of $n$ points of $\mathbb{R}^d$, where $f$ is the number of facets of the hull, its [output size](output-size-of-a-convex-hull-computation.md)?

The output size counts facets, not hull vertices, and, like the source, the question fixes no model of computation. The dimension starts at four because in dimensions two and three time $O(n \log f)$ is achieved, and in the plane this is worst-case optimal in the algebraic computation tree model. Against a lower bound of $\Omega(n \log f + f)$, for points in general position time $O((n + f) \log^{d-2} f)$ is achieved in dimensions four and five, computing a triangulation of the boundary of the hull, whose number of simplices is then of the order of $f$ (Chan, Snoeyink and Yap for $d = 4$; Amato and Ramos for $d = 4, 5$; Seidel, Sections 26.3 and 26.4), and in every fixed dimension the known upper bounds include [Chan's](chan-s-output-sensitive-hull-algorithm-in-fixed-dimension.md).

## Depends on

- [Output size of a convex hull computation](output-size-of-a-convex-hull-computation.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the best output-sensitive convex hull algorithm for $n$ points in $\mathbb{R}^d$?", with status "Open" (Statement and Status/Conjectures). "The lower bound is $\Omega( n \log f + f )$ for $f$ facets (the output size). The best upper bound to date is $O( n \log f + (nf)^{1-\delta} \log^{O(1)} n )$ with $\delta = 1/( \lfloor d/2 \rfloor + 1)$, which is optimal for sufficiently small $f$." (Partial and Related Results). Chan writes: "In any fixed dimension, the “gift-wrapping” algorithm of Swart [44] and the “beneath/beyond” algorithm of Seidel [41] achieve $O(nf)$ and $O(n^2 + f \log n)$ time respectively." and "Recently, Chan, Snoeyink, and Yap [7] have obtained an $O((n + f) \log^2 f)$-time algorithm in four dimensions; … Thus, there is still a large gap between the known upper bounds and the $\Omega(n \log f + f)$ lower bound for $d > 4$." (Section 1). Seidel writes that in the plane an $O(n \log M)$ algorithm "was also shown to be worst-case optimal in the algebraic computation tree model of computation", that in three dimensions Chazelle and Matoušek "obtained, at least theoretically, this optimal $O(n \log M)$ time bound", and that "Worst-case time bounds of $O((n + M) \log^{d-2} M)$ were achieved by Chan, Snoeyink, and Yap for $d = 4$, and by Amato and Ramos for $d = 4, 5$" (Section 26.4), $M$ being the size of the description computed, for a boundary description "the number of $(d-1)$-simplices in the boundary triangulation", which is "$\Theta(m)$ in the nondegenerate case, where $m$ is the number of facets of $P$" (Section 26.3).

## Sources

- [The Open Problems Project, problem 15](https://topp.openproblem.net/p15), source file `Problems/P.000015` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- T. M. Chan, "Output-sensitive results on convex hulls, extreme points, and related problems", *Discrete & Computational Geometry* 16 (1996), 369–387, doi:[10.1007/BF02712874](https://doi.org/10.1007/BF02712874); author version at <https://tmc.web.engr.illinois.edu/convj.pdf>: Section 1.
- R. Seidel, "Convex hull computations", Chapter 26 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap26.pdf>: Section 26.3 (the sizes of the descriptions) and Section 26.4 (the cases $d = 2, 3, 4, 5$).
