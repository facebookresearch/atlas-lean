# Global approximation by functions smooth up to the boundary on C¹ domains

On a bounded open domain with $C^1$ boundary, functions smooth up to the boundary are dense in $W^{k,p}(U)$ for every $1 \le p < \infty$.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set with $C^1$ boundary, let $k \ge 1$ be an integer, and let $1 \le p < \infty$. For every $u \in W^{k,p}(U)$ there exists a sequence $\{u_m\}_{m=1}^\infty \subset C^\infty(\overline{U})$ (restrictions to $\overline{U}$ of functions in $C_c^\infty(\mathbb{R}^n)$) such that

$$
\lim_{m \to \infty} \|u_m - u\|_{W^{k,p}(U)} = 0.
$$

The proof covers the compact boundary $\partial U$ by finitely many $C^1$ coordinate balls where $U$ lies strictly above a $C^1$ graph, shifts the function slightly outward along the local normal direction so the shifted domain contains the chart's intersection with $\overline{U}$, mollifies on the enlarged region, and patches with an interior approximation via a finite smooth partition of unity. Without boundary regularity, $C^\infty(\overline{U})$ can fail to be dense, for example on a slit disk.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](friedrichs-mollifier-sobolev-approximation.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.3.3, Theorem 3 (Global approximation by functions smooth up to the boundary), pp. 266–268.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.2, Corollary 9.8, p. 275.
