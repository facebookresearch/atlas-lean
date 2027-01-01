# Dual existence from an initial modified pressure

Let $\Omega\subset\mathbb R^3$ be a bounded open convex set of volume one, with $\overline\Omega\subset B(0,S)$ for $S>0$. Write $\lambda_\Omega=\mathcal L^3|_\Omega$. Suppose $P_0$ is a bounded convex function on $B(0,S)$ and

$$
(\nabla P_0)_\#\lambda_\Omega=\nu_0\,dX,
\qquad \nu_0\in L^p(\mathbb R^3),\qquad 1<p<\infty,
$$

with $\nu_0$ compactly supported. For every $T>0$ there is a solution $(\nu,P)$ of the [dual system](semigeostrophic-dual-system.md) on $[0,T)$ with these initial data. In particular, $(\nabla P_t)_\#\lambda_\Omega=\nu_t\,dX$ at each time, and the transport equation with $w_t=J(\mathrm{id}-\nabla P_t^*)$ holds in the weak sense with initial density $\nu_0$.

The solution can be chosen with the following properties:

- $\nu\in L^\infty(0,T;L^p(\mathbb R^3))$, the curve $t\mapsto\nu_t$ is weakly continuous in $L^p$ on $[0,T)$, and one ball contains the supports of all $\nu_t$.
- Each $P_t$ is convex on $\Omega$, $P\in L^\infty(0,T;W^{1,\infty}(\Omega))$ and $P\in C([0,T);W^{1,r}(\Omega))$ for every $1\le r<\infty$.
- $P_t^*(X)=\sup_{x\in\Omega}(x\cdot X-P_t(x))$ is convex on $\mathbb R^3$ at each time and locally bounded in space-time. Its gradient satisfies $\|\nabla P_t^*\|_{L^\infty(\mathbb R^3)}\le S$ at every time and depends continuously on time in $L^r(B(0,R);\mathbb R^3)$ for every $R>0$ and $1\le r<\infty$.

Here $W^{1,r}$ requires the function and its first weak derivatives to belong to $L^r$.

## Depends on

- [Dual semigeostrophic system for densities](semigeostrophic-dual-system.md)
- [Sobolev class on an open set](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Time-integrable Sobolev classes](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)

## Proof depends on

- [Compactness of the semigeostrophic time steps](semigeostrophic-time-steps.md)
- [Brenier polar factorization and the inverse transport](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/brenier-polar-factorization-vector-fields.md)

## Sources

- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, Theorem 2.1(i)–(v), pp. 4–6, in the convex, unit-volume case. The support assertion here is uniform containment, not the particular radius in (2.14).
