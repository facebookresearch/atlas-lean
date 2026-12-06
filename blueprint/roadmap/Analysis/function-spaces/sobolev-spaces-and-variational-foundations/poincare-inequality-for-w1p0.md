# Poincaré inequality on W^{1,p}_0(U)

On any open set $U \subseteq \mathbb{R}^n$ bounded in at least one coordinate direction, the $L^p$ norm of a function in $W^{1,p}_0(U)$ is bounded by a constant depending only on the slab width and $p$ times the $L^p$ norm of its weak gradient.

Let $U \subseteq \mathbb{R}^n$ be an open set contained in a slab of finite width $d > 0$ (in particular, any bounded open set of diameter $d$), and let $1 \le p < \infty$. Then there exists a constant $C = C(d, p) > 0$ (explicitly, $C \le d$, and in fact $C \le d \, p^{-1/p}$ by integrating along the bounded coordinate direction) such that for every $u \in W^{1,p}_0(U)$,

$$
\|u\|_{L^p(U)} \le C \, \|Du\|_{L^p(U)}.
$$

In particular, the gradient seminorm $\|Du\|_{L^p(U)}$ is an equivalent norm on $W^{1,p}_0(U)$, and for $p = 2$ the Dirichlet inner product $\int_U Du \cdot Dv\,dx$ defines an equivalent Hilbert norm on $H^1_0(U)$. The proof integrates $\partial_{x_1} \varphi$ across the slab of width $d$ for $\varphi \in C_c^\infty(U)$, applies Hölder's inequality, integrates in the remaining variables, and passes to the limit by density of $C_c^\infty(U)$ in $W^{1,p}_0(U)$.

## Depends on

- [Zero-boundary Sobolev space W^{k,p}_0(U) and its dual W^{-1,p'}(U)](zero-boundary-sobolev-space-wkp0.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Zero-boundary Sobolev space W^{k,p}_0(U) and its dual W^{-1,p'}(U)](zero-boundary-sobolev-space-wkp0.md)

## Sources

- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.4, Corollary 9.19, p. 290.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.6.1, Theorem 3 (subcritical case $1 \le p < n$ on bounded domains), p. 279.
