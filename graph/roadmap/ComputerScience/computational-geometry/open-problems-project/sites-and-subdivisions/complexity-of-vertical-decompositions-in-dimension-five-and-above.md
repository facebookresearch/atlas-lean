# Complexity of vertical decompositions in dimension five and above

For each fixed dimension $d \ge 5$ and degree bound $s \ge 1$, what is the order of growth in $n$ of $\mathrm{VD}_{d,s}(n)$, the largest complexity of the [vertical decomposition](vertical-decomposition-of-an-arrangement-of-surfaces.md) of an arrangement of $n$ surface patches in $\mathbb{R}^d$ of degree at most $s$?

Constants may depend on $d$ and $s$, and the question concerns the exponent of $n$ as a function of $d$. The known bounds are $\mathrm{VD}_{d,s}(n) = \Omega(n^d)$, since an arrangement of $n$ such patches can have $\Theta(n^d)$ cells and each cell contains a cell of the decomposition, and the [upper bound](vertical-decompositions-have-complexity-n-to-the-2d-minus-4.md) $\mathrm{VD}_{d,s}(n) = O(n^{2d-4+\varepsilon})$ for every $\varepsilon > 0$, which for $d = 4$ is within $n^{\varepsilon}$ of the lower bound.

## Depends on

- [Vertical decomposition of an arrangement of surfaces](vertical-decomposition-of-an-arrangement-of-surfaces.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the complexity of the vertical decomposition of $n$ surfaces in $\mathbb{R}^d$, $d \ge 5$?", with status "Open" (Statement and Status/Conjectures). "The lower bound of $\Omega(n^d)$ was nearly achieved up to $d=3$, but a gap remained for $d \ge 4$. A recent result covers $d=4$ and achieves $O(n^{2d-4+\epsilon})$ for general $d$, leaving a gap for $d \ge 5$." (Partial and Related Results). Koltun writes: "Our four-dimensional result suggests (and we conjecture so) that the naive lower bound of $\Omega(n^d)$ is closer to the truth than the best-known upper bound (given by Theorem 4.1). The case $d = 5$ is clearly the next problem to tackle." (Section 6).

## Sources

- [The Open Problems Project, problem 19](https://topp.openproblem.net/p19), source file `Problems/P.000019` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- V. Koltun, "Almost tight upper bounds for vertical decompositions in four dimensions", *Journal of the ACM* 51 (2004), 699–730, doi:[10.1145/1017460.1017461](https://doi.org/10.1145/1017460.1017461); preliminary version in *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science* (2001), 56–65: Section 1 (an arrangement of $n$ surfaces subdivides $\mathbb{R}^d$ into $\Theta(n^d)$ cells, so that the maximum complexity of a decomposition into elementary cells is $\Omega(n^d)$, and "the only known lower bound is the trivial $\Omega(n^d)$") and Section 6.
