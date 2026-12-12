# Output-sensitive convex hulls in dimension four and above

For each fixed dimension $d \ge 4$, what is the least worst-case running time, as a function of $n$ and $f$, of an algorithm that computes the convex hull of a set of $n$ points of $\mathbb{R}^d$, where $f$ is the number of facets of the hull, its [output size](output-size-of-a-convex-hull-computation.md)?

The output size counts facets, not hull vertices, and, like the source, the question fixes no model of computation. The known bounds leave a gap between a lower bound of $\Omega(n \log f + f)$ and [Chan's upper bound](chan-s-output-sensitive-hull-algorithm-in-fixed-dimension.md). In dimensions two and three, time $O(n \log f)$ is achieved and is optimal.

## Depends on

- [Output size of a convex hull computation](output-size-of-a-convex-hull-computation.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the best output-sensitive convex hull algorithm for $n$ points in $\mathbb{R}^d$?", with status "Open" (Statement and Status/Conjectures). "The lower bound is $\Omega( n \log f + f )$ for $f$ facets (the output size). The best upper bound to date is $O( n \log f + (nf)^{1-\delta} \log^{O(1)} n )$ with $\delta = 1/( \lfloor d/2 \rfloor + 1)$, which is optimal for sufficiently small $f$." (Partial and Related Results). Chan writes that "there is still a large gap between the known upper bounds and the $\Omega(n \log f + f)$ lower bound for $d > 4$" (Section 1). In the plane, an $O(n \log M)$ algorithm "was also shown to be worst-case optimal in the algebraic computation tree model of computation", and in three dimensions the "optimal output-size sensitive bound" $O(n \log M)$ was achieved deterministically by Chazelle and Matoušek and later by Chan (Seidel, Section 26.3.2).

## Sources

- [The Open Problems Project, problem 15](https://topp.openproblem.net/p15), source file `Problems/P.000015` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- T. M. Chan, "Output-sensitive results on convex hulls, extreme points, and related problems", *Discrete & Computational Geometry* 16 (1996), 369–387, doi:[10.1007/BF02712874](https://doi.org/10.1007/BF02712874); author version at <https://tmc.web.engr.illinois.edu/convj.pdf>: Section 1.
- R. Seidel, "Convex hull computations", Chapter 26 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap26.pdf>: Section 26.3.2 (the two- and three-dimensional cases).
