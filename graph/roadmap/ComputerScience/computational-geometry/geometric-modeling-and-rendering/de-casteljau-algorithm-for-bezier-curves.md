# Operation count of the de Casteljau algorithm

For control points $c_0, \dots, c_n$ in a real vector space and $t \in \mathbb{R}$, the de Casteljau triangle is given by $c^0_i = c_i$ and $c^r_i = (1 - t) c^{r-1}_i + t c^{r-1}_{i+1}$ for $1 \le r \le n$ and $0 \le i \le n - r$. Row $r$ takes $n - r + 1$ affine combinations of two points, so the whole triangle takes $n + (n - 1) + \dots + 1 = n(n+1)/2$ of them.

That $c^n_0$ is the point at $t$ of the Bézier curve of $c_0, \dots, c_n$, and $c^r_i$ that of the curve of $c_i, \dots, c_{i+r}$, is [De Casteljau evaluation](de-casteljau-eq-curve.md).

## Depends on

- [De Casteljau](de-casteljau.md)

## Sources

- M. S. Floater, [*Lecture 8: Bézier curves*](https://www.uio.no/studier/emner/matnat/math/MAT3110/h26/undervisningsmateriale/bezier1.pdf), University of Oslo, October 8, 2018, §4, equations (6)–(8), pp. 5–7 (the triangle).
- L. H. Bezerra and L. K. Sacht, “On computing Bézier curves by Pascal matrix methods”, *Applied Mathematics and Computation* 217(24) (2011), 10118–10128, §1 (the degree-$(n-1)$ operation count, reindexed here for degree $n$).
