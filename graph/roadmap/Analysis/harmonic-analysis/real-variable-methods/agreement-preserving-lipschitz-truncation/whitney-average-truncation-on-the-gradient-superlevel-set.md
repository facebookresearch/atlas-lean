# Whitney-average truncation on the gradient superlevel set

Let $u\in W^{1,p}(\mathbb R^n)$ be real valued, $1<p<\infty$, and $\lambda>0$. For the Euclidean length $|\nabla u|$ of the weak gradient, write $M(|\nabla u|)(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|\nabla u(y)|\,dy$, using Lebesgue measure and open balls centered at $x$. This time the open set to be modified is

$$
O_\lambda=\{x:M(|\nabla u|)(x)>\lambda\};
$$

There is no cutoff on $|u|$. Use the source’s Whitney decomposition of $O_\lambda$: the cube interiors are disjoint and their closures cover it, $4Q_i\subset O_\lambda$, and their diameters are comparable to their distances from the complement. The comparison constants and the overlap bound of the doubled cubes depend only on dimension; the family is locally finite in $O_\lambda$. Here a dilate is concentric with the original cube. Use the associated locally finite nonnegative smooth partition of unity $\phi_i$ on $O_\lambda$, supported in $2Q_i$, with $\sum_i\phi_i=1$ there and $|\nabla\phi_i|\le C(n)/\operatorname{diam}(Q_i)$. Define $w_\lambda=u$ almost everywhere off $O_\lambda$, and on $O_\lambda$ set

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
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md): Kinnunen’s displayed finite-exponent norm takes the $p$th root of the sum of the component $p$th powers; the linked sum of component norms is equivalent (Remarks 1.9(2), p. 5).
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): on the open manifold $O_\lambda$ a locally finite sum can be differentiated termwise, and $\sum_i\nabla\phi_i=0$. This is the cancellation used to subtract the common value $u(x)$ from all cube averages. The required diameter-scaled derivative bounds come from the Whitney construction, not from the general partition theorem.
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): use normalized volume on $2Q_i$ and the convex function $s\mapsto |s|^p$ to bound the $p$th power of each signed cube mean by the mean of $|u|^p$. Bounded overlap controls their sum on $O_\lambda$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the maximal function is finite almost everywhere by its $L^p$ bound, so $1_{O_\lambda}$ tends to zero almost everywhere; apply domination to $|u|^p$ and the $p$th powers of its first weak partials on $O_\lambda$.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): the error in the full norm is supported, for values and almost everywhere for gradients, on the modified set. There the triangle inequality and the local norm estimate bound it by the input norm on that set.

## Expansion

Attach the good-point and cube comparisons (5.52), (5.63)–(5.67) for the global Lipschitz representative, the two-point Sobolev criterion of Theorem 5.57 and strong maximal bound used for membership, and the same-cube Poincaré estimate after cancellation of the partition derivatives for the local norm bound (pp. 150–152, 156–162).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Whitney construction and Lipschitz claim, pp. 156–160](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=159); [local Sobolev norm estimate and convergence, pp. 161–162](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=164). For the same-cube Poincaré inequality see Theorem 3.12, pp. 70–71; for equality of weak gradients on the unchanged set apply Remarks 2.4(1), p. 31, to the difference.
