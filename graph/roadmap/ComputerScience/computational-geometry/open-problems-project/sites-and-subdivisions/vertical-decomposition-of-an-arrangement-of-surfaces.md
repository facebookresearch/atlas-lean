# Vertical decomposition of an arrangement of surfaces

Fix a dimension $d \ge 2$ and a degree bound $s \ge 1$, and let $\Gamma$ be a collection of $n$ *surface patches* in $\mathbb{R}^d$ of degree at most $s$: each $S \in \Gamma$ is a connected portion of the graph of an algebraic function of $x_1, \dots, x_{d-1}$ of degree at most $s$, whose relative boundary $\partial S$ is defined by at most $s$ algebraic surfaces of degree at most $s$. (Any semi-algebraic surface of constant description complexity splits into a constant number of such patches.)

The *arrangement* $\mathcal{A}(\Gamma)$ is the subdivision of $\mathbb{R}^d$ into relatively open *cells*, of dimensions $0$ to $d$: each cell is a maximal connected set of points that lie in a fixed (possibly empty) subset of the patches of $\Gamma$ and in no other patch of $\Gamma$.

The *vertical decomposition* $\mathcal{V}(\Gamma)$ refines $\mathcal{A}(\Gamma)$ by a construction that recurses on the dimension (Chazelle, Edelsbrunner, Guibas and Sharir):

1. For each $S \in \Gamma$, erect an $x_d$-vertical *visibility wall* on $\partial S$: the union of all $x_d$-vertical segments, possibly unbounded, that have an endpoint on $\partial S$ and whose relative interiors meet no patch of $\Gamma$. Erect such a wall on $S \cap T$ for each pair $S, T \in \Gamma$. The walls cut the cells of $\mathcal{A}(\Gamma)$ into *prisms*, each with its floor, if it has one, in a single patch of $\Gamma$, and likewise its ceiling.
2. Project each prism $P$ onto $\mathbb{R}^{d-1}$ along the $x_d$-axis. Decompose the projection, a semi-algebraic region of $\mathbb{R}^{d-1}$, in the same way one dimension lower: erect $x_{d-1}$-vertical visibility walls inside it on the $(d-3)$-dimensional features of its boundary and on the *silhouettes* of its $(d-2)$-dimensional faces, the loci of their points of $x_{d-1}$-vertical tangency; then continue in the same way in dimensions $d - 2, \dots, 1$. Lift every wall so obtained along the $x_d$-axis to the part of $P$ above it.

The resulting cells, of all dimensions, cover $\mathbb{R}^d$; each lies in a single cell of $\mathcal{A}(\Gamma)$ and has constant description complexity. The *complexity* of $\mathcal{V}(\Gamma)$ is its number of cells, and

$$\mathrm{VD}_{d,s}(n)$$

denotes the largest complexity of $\mathcal{V}(\Gamma)$ over all collections $\Gamma$ of $n$ surface patches in $\mathbb{R}^d$ of degree at most $s$.

The three parameters play different roles. The number $n$ of patches is the variable; the dimension $d$ and the degree bound $s$ are fixed. A bound such as $\mathrm{VD}_{d,s}(n) = O(n^{q + \varepsilon})$ for every $\varepsilon > 0$ means that for each $\varepsilon > 0$ there is a constant $c$, depending on $d$, $s$ and $\varepsilon$, with $\mathrm{VD}_{d,s}(n) \le c\, n^{q+\varepsilon}$ for all $n$. The exponent $q$ may depend on $d$, but not on $s$ or $n$.

## Related topics

- [Trapezoidal map](../../point-location/trapezoidal-map.md): the two-dimensional vertical decomposition of a set of segments.

## Sources

- V. Koltun, "Almost tight upper bounds for vertical decompositions in four dimensions", *Journal of the ACM* 51 (2004), 699–730, doi:[10.1145/1017460.1017461](https://doi.org/10.1145/1017460.1017461); preliminary version in *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science* (2001), 56–65: Section 1 (the arrangement of $n$ fixed-degree algebraic surfaces or surface patches; decompositions into relatively open elementary cells of constant description complexity, each in a cell of the arrangement, whose complexity is their number of cells; footnote 1, "all parameters except for $n$ are fixed constants", constants of proportionality depending "on $d$ and on the maximum degree"; footnote 2, the meaning of $O(n^{q+\varepsilon})$) and Section 2 (the surface patches, and the construction in four dimensions: the $z$-vertical visibility walls on $\partial S$ and on $S \cap T$, the prisms with floor and ceiling in single surfaces, and the recursive decomposition of their projections by walls on edges and on silhouettes; the complexity of $\mathcal{V}(\Gamma)$ as its number of cells).
- D. Halperin and M. Sharir, "Arrangements", Chapter 28 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap28.pdf>: Section 28.3.2 (the vertical decomposition, "defined recursively and is presented in full generality in [CEGS91]").
- B. Chazelle, H. Edelsbrunner, L. J. Guibas and M. Sharir, "A singly exponential stratification scheme for real semi-algebraic varieties and its applications", *Theoretical Computer Science* 84 (1991), 77–105, doi:[10.1016/0304-3975(91)90261-Y](https://doi.org/10.1016/0304-3975(91)90261-Y): the construction in every dimension.
