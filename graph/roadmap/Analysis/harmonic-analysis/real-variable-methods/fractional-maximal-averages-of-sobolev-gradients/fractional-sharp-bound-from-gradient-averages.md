# Fractional sharp maximal bound from gradient averages

Let $n\ge1$, let $0\le\alpha<1$, and let $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ be real valued, so $u$ and its first weak derivatives are locally Lebesgue integrable. For every center $x$ and every finite $R>0$,

$$
\sup_{0<r<R}\frac{r^{\alpha-1}}{|B(x,r)|}\int_{B(x,r)}|u(z)-u_{B(x,r)}|\,dz
\ \le\ C(n)\,M_{\alpha,R}(|\nabla u|)(x).
$$

Here $u_B=|B|^{-1}\int_B u$, $|\nabla u|$ is the Euclidean length of the weak gradient, and the right side takes the supremum of $r^\alpha$ times its mean over the same balls. The left side is the fractional sharp maximal function of order $1-\alpha$.

## Depends on

- [Fractional maximal function with a radius cutoff](fractional-maximal-function-with-a-radius-cutoff.md)
- [Fractional sharp maximal function](../regularity-from-sharp-maximal-functions/fractional-sharp-maximal-function.md): the left side is $u^{\#}_{1-\alpha,R}(x)$, of order $1-\alpha>0$.
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): require order-one, exponent-one Sobolev membership on every relatively compact open set, not global integrability on the whole space.
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md): the quantity averaged on the right is the Euclidean length of the vector of weak first derivatives.
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Mean oscillation on a real interval from the weak derivative](mean-oscillation-on-a-real-interval.md): for dimension one.
- [Endpoint mean oscillation with the gradient on the same ball](../../../function-spaces/sobolev-embedding-theorem/endpoint-sobolev-poincare-on-balls/endpoint-mean-oscillation-with-the-gradient-on-the-same-ball.md): for $n\ge2$ use the exponent $n/(n-1)$.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): compare the $L^1$ and $L^{n/(n-1)}$ norms for normalized volume on the ball.
- [Real power with the exponent decreased by one](real-power-with-exponent-decreased-by-one.md)
- [Multiplication through a supremum of extended nonnegative numbers](constant-factor-in-an-extended-supremum.md): both suprema use the same open range of radii and may be infinite.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University lecture notes, PDF of 20 September 2026, [§5.5, Definition 5.51, the ball inequality that follows it and (5.52), p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153). For the higher-dimensional estimate see [§5.3, Theorem 5.28, pp. 138–139](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=141). The interval case does not use the exponent $n/(n-1)$.

## Related topics

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): the domain estimate allows a domain-dependent constant; the ball estimate here specifies the dependence on the radius.
