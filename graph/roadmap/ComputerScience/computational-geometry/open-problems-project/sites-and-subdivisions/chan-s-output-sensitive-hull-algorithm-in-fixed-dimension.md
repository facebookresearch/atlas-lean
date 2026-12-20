# Chan's output-sensitive hull algorithm in fixed dimension

Fix a dimension $d \ge 2$. For every set $P$ of $n$ points of $\mathbb{R}^d$ in general position, the convex hull of $P$ can be computed in time

$$O\big(n \log f + (n f)^{1 - 1/(\lfloor d/2 \rfloor + 1)} \log^{O(1)} n\big),$$

where $f$ is the number of facets of $\operatorname{conv}(P)$, its [output size](output-size-of-a-convex-hull-computation.md) (Chan).

## Depends on

- [Output size of a convex hull computation](output-size-of-a-convex-hull-computation.md)

## Proof depends on

The source's proof uses data structures for ray shooting in polytopes (Chan, Sections 2 and 4); no page of the graph states them yet.

## Remarks

The source's claims beyond the statement above. Chan states the bound for "the $f$-face convex hull" and writes that "this is optimal if $f = O(n^{1/\lfloor d/2 \rfloor}/\log^K n)$ for some sufficiently large constant $K$" (abstract), and that "In all of our algorithms, the input is assumed to be in general position" (abstract). TOPP 15 calls it "The best upper bound to date", "which is optimal for sufficiently small $f$" (Partial and Related Results).

## Sources

- T. M. Chan, "Output-sensitive results on convex hulls, extreme points, and related problems", *Discrete & Computational Geometry* 16 (1996), 369–387, doi:[10.1007/BF02712874](https://doi.org/10.1007/BF02712874); author version at <https://tmc.web.engr.illinois.edu/convj.pdf>: Theorem 4.1 (the time bound, $f$ being the number of hull faces, with the input in general position).
- R. Seidel, "Convex hull computations", Chapter 26 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap26.pdf>: Section 26.3 (the sizes of the combinatorial descriptions, the total number of faces among them, "are $\Theta(m)$ in the nondegenerate case, where $m$ is the number of facets of $P$ (in a way the output size)") and Section 26.3.2 (for fixed $d > 3$ and input in nondegenerate position, Chan's gift-wrapping algorithm runs in time $O(n \log M + (nM)^{1-1/(\lfloor d/2 \rfloor+1)} \log^{O(1)} n)$, $M$ being the number of facets).
- [The Open Problems Project, problem 15](https://topp.openproblem.net/p15), source file `Problems/P.000015` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Partial and Related Results.
