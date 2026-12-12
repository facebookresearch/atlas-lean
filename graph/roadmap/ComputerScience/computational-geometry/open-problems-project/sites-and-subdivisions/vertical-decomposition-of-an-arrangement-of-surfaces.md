# Vertical decomposition of an arrangement of surfaces

Fix a dimension $d \ge 2$ and a bound $s \ge 1$, and let $\Gamma$ be a collection of $n$ *surface patches* in $\mathbb{R}^d$ of complexity at most $s$: each $\gamma \in \Gamma$ is the set of points of the zero set $\{Q = 0\}$ of a polynomial $Q$ that satisfy a Boolean combination of at most $s$ inequalities $P_j \ge 0$ or $P_j \le 0$, where $Q$ and the $P_j$ are polynomials in $x_1, \dots, x_d$ of degree at most $s$, and every point of $\gamma$ has local dimension $d - 1$.

The *arrangement* $\mathcal{A}(\Gamma)$ is the subdivision of $\mathbb{R}^d$ into relatively open *cells*, of dimensions $0$ to $d$: each cell is a maximal connected set of points that lie in a fixed (possibly empty) subset of the patches of $\Gamma$ and in no other patch of $\Gamma$.

The *vertical decomposition* $\mathcal{V}(\Gamma)$ refines $\mathcal{A}(\Gamma)$ by a construction that recurses on the dimension. For a $d$-dimensional cell $C$ of $\mathcal{A}(\Gamma)$:

1. Erect vertical walls, in the $x_d$-direction, up and down within $C$ from each $(d-2)$-dimensional face of $C$ and from the points of vertical tangency of its boundary, the points where the tangent hyperplane is parallel to the $x_d$-direction; extend each wall until it hits another patch, or to infinity if it hits none. This cuts $C$ into subcells, each with a unique top facet and a unique bottom facet, and each meeting every vertical line in a connected, possibly empty, interval.
2. Project each subcell $\tau$ onto the hyperplane $x_d = 0$, and compute the vertical decomposition of the projection $\tau^*$ by the same construction in $\mathbb{R}^{d-1}$, continuing the recursion down to dimension one.
3. Lift each cell $c$ of the decomposition of $\tau^*$ back to the vertical cylinder $c \times \mathbb{R}$, clipped to $\tau$.

Applying this to each cell of $\mathcal{A}(\Gamma)$ gives $\mathcal{V}(\Gamma)$.

The resulting cells, of all dimensions, cover $\mathbb{R}^d$; each lies in a single cell of $\mathcal{A}(\Gamma)$ and has constant description complexity. The *complexity* of $\mathcal{V}(\Gamma)$ is its number of cells, and

$$\mathrm{VD}_{d,s}(n)$$

denotes the largest complexity of $\mathcal{V}(\Gamma)$ over all collections $\Gamma$ of $n$ surface patches in $\mathbb{R}^d$ of complexity at most $s$.

The three parameters play different roles. The number $n$ of patches is the variable; the dimension $d$ and the bound $s$ on the degrees and the number of polynomials defining a patch are fixed. A bound such as $\mathrm{VD}_{d,s}(n) = O(n^{q + \varepsilon})$ for every $\varepsilon > 0$ means that for each $\varepsilon > 0$ there is a constant $c$, depending on $d$, $s$ and $\varepsilon$, with $\mathrm{VD}_{d,s}(n) \le c\, n^{q+\varepsilon}$ for all $n$. The exponent $q$ may depend on $d$, but not on $s$ or $n$.

## Related topics

- [Trapezoidal map](../../point-location/trapezoidal-map.md): the two-dimensional vertical decomposition of a set of segments.

## Sources

- P. K. Agarwal and M. Sharir, "Arrangements and their applications", in *Handbook of Computational Geometry*, J.-R. Sack and J. Urrutia (eds.), North-Holland, 2000, 49–119, doi:[10.1016/B978-044482537-7/50003-6](https://doi.org/10.1016/B978-044482537-7/50003-6); preprint at <https://www.cs.tau.ac.il/~michas/arrsurv.pdf>: Section 2 (the arrangement of $n$ surface patches; assumptions (A1) and (A2), a patch being of the form $(Q = 0) \wedge F(P_1 \ge 0, \dots, P_u \le 0)$ with $u$ constant, $F$ a Boolean formula and all degrees at most a constant $b$, every point of local dimension $d - 1$) and Section 10.2 (the vertical decomposition of a cell: walls erected in the $x_d$-direction from each $(d-2)$-dimensional face and from points of vertical tangency, subcells with a unique top and bottom facet, projection onto $x_d = 0$, recursion until $d = 1$, and lifting to clipped vertical cylinders; Theorem 10.1 counts "The number of cells in the vertical decomposition").
- V. Koltun, "Almost tight upper bounds for vertical decompositions in four dimensions", *Journal of the ACM* 51 (2004), 699–730, doi:[10.1145/1017460.1017461](https://doi.org/10.1145/1017460.1017461); preliminary version in *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science* (2001), 56–65: Section 1 (the arrangement of $n$ fixed-degree algebraic surfaces or surface patches; decompositions into relatively open elementary cells of constant description complexity, each in a cell of the arrangement, whose complexity is their number of cells; footnote 1, "all parameters except for $n$ are fixed constants", constants of proportionality depending "on $d$ and on the maximum degree"; footnote 2, the meaning of $O(n^{q+\varepsilon})$) and Section 2 (the construction in four dimensions in detail, and the complexity of $\mathcal{V}(\Gamma)$ as its number of cells).
- D. Halperin and M. Sharir, "Arrangements", Chapter 28 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap28.pdf>: Section 28.3.2 (the vertical decomposition and its recursive definition).
