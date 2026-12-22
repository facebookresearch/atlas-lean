# Failure of two-point control across a slit disk

Let $\Omega=\{z\in\mathbb R^2:|z|<1\}\setminus\{(s,0):-1<s\le0\}$. Write $\theta(z)\in(-\pi,\pi)$ for the polar angle on this slit disk and $t_+=\max(t,0)$. For

$$
u(z)=(2|z|-1)_+\,\theta(z)
$$

and every $1<p<\infty$, there is no nonnegative measurable $g\in L^p(\Omega)$ satisfying, for some Lebesgue-null set $N\subset\Omega$,

$$
|u(z)-u(w)|\le |z-w|\,[g(z)+g(w)]\qquad(z,w\in\Omega\setminus N,\ z\ne w).
$$

## Depends on

- [Argument of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md): use the argument in the principal range on the slit disk.
- [Euclidean space $\mathbb{R}^n$](../sobolev-embedding-theorem/e.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): for $z=(s,t)$ in the disk with $s<-3/4$ and $t>0$, the angle exceeds $\pi/2$ and $2|z|-1>1/2$. Hence $u(s,t)>1/2$ but $u(s,-t)<-1/2$.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): reflection across the slit preserves planar null sets (apply the one-dimensional reflection in the vertical coordinate). For almost every such $(s,t)$ the two-point bound therefore forces $g(s,t)+g(s,-t)>1/(2t)$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): integrate over an upper rectangle adjacent to the slit, for instance $-7/8<s<-3/4$, $0<t<1/4$. The $p$-th power of the reflected sum is bounded by $2^{p-1}$ times the sum of the two $p$-th powers. Its lower bound has infinite integral since $\int_0^{1/4}t^{-p}\,dt=\infty$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.4, Example 5.43, reflected-point argument, p. 147](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=150).
