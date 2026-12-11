# Whitney-average truncation on the gradient superlevel set

Let $u\in W^{1,p}(\mathbb R^n)$ be real valued, $1<p<\infty$, and $\lambda>0$. For the Euclidean length $|\nabla u|$ of the weak gradient, write $M(|\nabla u|)(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|\nabla u(y)|\,dy$, using Lebesgue measure and open balls centered at $x$. This time the open set to be modified is

$$
O_\lambda=\{x:M(|\nabla u|)(x)>\lambda\};
$$

there is no cutoff on $|u|$. Use Whitney cubes $Q_i$ with disjoint interiors whose closures cover $O_\lambda$, with $4Q_i\subset O_\lambda$ and side length comparable to the distance to the complement. The doubled cubes $2Q_i$ have bounded overlap. Use the associated nonnegative smooth partition $\phi_i$ on $O_\lambda$, supported in $2Q_i$, with $\sum_i\phi_i=1$ there and $|\nabla\phi_i|\le C(n)/\operatorname{diam}(Q_i)$. Define $w_\lambda=u$ almost everywhere off $O_\lambda$, and on $O_\lambda$ set

$$
w_\lambda(x)=\sum_i\phi_i(x)\,\frac{1}{|2Q_i|}\int_{2Q_i}u(y)\,dy.
$$

This truncation is smooth on $O_\lambda$ and has a globally $C(n)\lambda$-Lipschitz representative in $W^{1,p}(\mathbb R^n)$. Its norm on the modified set satisfies

$$
\|w_\lambda\|_{W^{1,p}(O_\lambda)}\le C(n,p)\,\|u\|_{W^{1,p}(O_\lambda)}.
$$

In particular $w_\lambda\to u$ in $W^{1,p}(\mathbb R^n)$ as $\lambda\to\infty$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): the error in the full norm is supported, for values and almost everywhere for gradients, on the modified set. There the triangle inequality and the local norm estimate bound it by the input norm on that set.

## Expansion

Supply the Whitney partition estimates (5.63)–(5.67) and the cube Poincaré bound after cancellation of the partition derivatives in the local norm estimate on pp. 161–162.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Whitney construction and Lipschitz claim, pp. 156–160](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=159); [local Sobolev norm estimate and convergence, pp. 161–162](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=164).
