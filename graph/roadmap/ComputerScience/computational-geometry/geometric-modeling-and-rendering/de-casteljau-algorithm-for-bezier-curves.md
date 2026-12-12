# The de Casteljau algorithm for Bézier curves

For control points $c_0, \dots, c_n$ and $t \in \mathbb{R}$, set $c^0_i = c_i$ and $c^r_i = (1 - t) c^{r-1}_i + t c^{r-1}_{i+1}$ for $1 \le r \le n$ and $0 \le i \le n - r$. Then $c^n_0 = p(t)$, the value at $t$ of the Bézier curve of $c_0, \dots, c_n$; more generally $c^r_i$ is the value at $t$ of the Bézier curve of $c_i, \dots, c_{i+r}$. The computation uses $n(n+1)/2$ affine combinations.

## Depends on

- [Endpoint interpolation and convex-hull property of Bézier curves](bezier-curves-and-the-bernstein-basis.md)

## Sources

- M. S. Floater, [*Lecture 8: Bézier curves*](https://www.uio.no/studier/emner/matnat/math/MAT3110/h26/undervisningsmateriale/bezier1.pdf), University of Oslo, October 8, 2018, §4, equations (6)–(8), pp. 5–7.
- L. H. Bezerra and L. K. Sacht, “On computing Bézier curves by Pascal matrix methods”, *Applied Mathematics and Computation* 217(24) (2011), 10118–10128, §1 (the degree-$(n-1)$ operation count, reindexed here for degree $n$).
