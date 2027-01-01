# Sobolev–Poincaré inequality on a John domain

Let $1<p<n$, let $p^*=np/(n-p)$ and let $\Omega\subset\mathbb R^n$ be a bounded John domain with constant $c_J$. There is a constant depending only on $n,p,c_J$ such that every real $u\in C^\infty(\Omega)\cap W^{1,p}(\Omega)$ satisfies

$$
\left(\int_\Omega |u(x)-u_\Omega|^{p^*}\,dx\right)^{1/p^*}
\le C(n,p,c_J)\left(\int_\Omega |\nabla u(x)|^p\,dx\right)^{1/p},
\qquad u_\Omega=\frac{1}{|\Omega|}\int_\Omega u(x)\,dx.
$$

These are integrals, not averages, in the two norms. No zero boundary values or smooth boundary are assumed.

## Depends on

- [Bounded John domain](bounded-john-domain.md): the center lies inside the domain and the paths obey the displacement condition.
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the function and its weak first derivatives lie in $L^p$ on the domain.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the hypothesis $u\in C^\infty(\Omega)$ means smoothness to every finite order on the open domain, not smooth extension to its boundary.
- [Weak derivative of order `m` on a set](../../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): the components of $\nabla u$ are the first weak derivatives on $\Omega$.
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md): $u_\Omega$ is the Lebesgue mean on the entire domain.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the two exponents are $p^*$ for the centered function and $p$ for the gradient length.

## Proof depends on

- [Pointwise potential estimate on a John domain](pointwise-potential-estimate-on-a-john-domain.md): the almost-everywhere bound for $|u-u_\Omega|$ by the order-one potential of $|\nabla u|\mathbf 1_\Omega$, with constant depending only on $n,c_J$.
- [Restricting the measure computes an indicator seminorm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/indicators-in-lp-spaces/restricting-the-measure-computes-an-indicator-se.md): the $L^p$ norm of $|\nabla u|$ on $\Omega$ equals the whole-space norm of its zero extension.
- [Strong $L^p$ to $L^q$ bound for Riesz potentials](../../../harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/strong-lp-to-lq-bound-for-riesz-potentials.md): the $L^p(\mathbb R^n)\to L^{p^*}(\mathbb R^n)$ bound for the unnormalized potential of order one, for $1<p<n$.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): comparison of the integrals of the nonnegative $p^*$-th powers under almost-everywhere domination.

## Expansion

The outstanding proof input for strong fractional integration is the [strong $L^p$ bound for centered maximal averages](../../../harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md) on $\mathbb R^n$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.4, “Sobolev inequalities on domains”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=144), Department of Mathematics, Aalto University, 2026, Theorem 5.33, printed p. 141 (range beside the inequality), proof pp. 141–143; §5.2, Theorem 5.17, pp. 129–130.

## Related topics

- [Sobolev–Gagliardo–Nirenberg embedding on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-embedding-on-domains.md): that embedding uses a bounded domain with smooth boundary and the full Sobolev norm, not a mean-subtracted inequality controlled by the John constant.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): the domain Poincaré–Wirtinger inequality has the same exponent on both sides, rather than the critical Sobolev exponent on the left.
