# Sobolev trace inequality on bounded Lipschitz domains and simplex faces

Every $W^{1,p}$ function on a bounded Lipschitz domain admits a well-defined $L^p$ boundary trace, and on a shape-regular simplex the trace norm on any $(d-1)$-face scales explicitly with the simplex diameter.

Let $d \ge 2$, let $D \subset \mathbb{R}^d$ be a bounded open Lipschitz domain (in particular, any nondegenerate $d$-simplex $T$) equipped with $(d-1)$-dimensional Hausdorff measure on $\partial D$, and let $1 \le p < \infty$. Then there exists a unique bounded linear trace operator $\gamma_0 : W^{1,p}(D) \to L^p(\partial D)$ such that $\gamma_0 u = u|_{\partial D}$ whenever $u \in C^0(\overline{D}) \cap W^{1,p}(D)$, and

$$
\|\gamma_0 u\|_{L^p(\partial D)} \le C(d, p, D) \, \|u\|_{W^{1,p}(D)} \qquad \text{for all } u \in W^{1,p}(D).
$$

On a $d$-simplex $T$ of diameter $h_T$ and inradius $\rho_T$ (shape ratio $\sigma = h_T / \rho_T$), affine scaling to the reference simplex yields for every $(d-1)$-face $F \subset \partial T$ and every $u \in W^{1,p}(T)$:

$$
\|\gamma_0 u\|_{L^p(F)} \le C(d, p, \sigma) \Bigl( h_T^{-1/p} \|u\|_{L^p(T)} + h_T^{1 - 1/p} |u|_{W^{1,p}(T)} \Bigr),
$$

derived directly from the reference-simplex trace inequality via $|F| / |\hat{F}| \le C h_T^{d-1}$, $|\det B_T| \ge c \rho_T^d$, $\|B_T\|_2 \le h_T / (2\hat{\rho})$, and $h_T / \rho_T \le \sigma$. This provides continuity of face integrals in Scott–Zhang quasi-interpolation, Raviart–Thomas normal-flux degrees of freedom on $H^1(\Omega)^d$, and residual a posteriori jump estimators.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Bounded Lipschitz domain](../../../partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)

## Proof depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Bounded Lipschitz domain](../../../partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)

## Sources

- [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., CRC Press, 2015](https://doi.org/10.1201/b18333), Section 4.3, Theorem 1 (Trace Theorem on bounded Lipschitz domains), pp. 146–149.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 1, Section 1.6 (Trace Theorems), Theorem 1.6.6, pp. 36–38, and Chapter 10, Section 10.3, pp. 282–284.
