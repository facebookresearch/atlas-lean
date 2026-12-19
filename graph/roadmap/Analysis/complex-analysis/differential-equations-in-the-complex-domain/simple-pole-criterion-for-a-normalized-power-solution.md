# A first-order scalar equation has a normalized power solution exactly when its coefficient has at most a simple pole

Let $p$ be holomorphic on $0<|z|<R$. Consider $u'(z)+p(z)u(z)=0$ near zero. On a slit disc use the branch $z^\alpha=\exp(\alpha\operatorname{Log}z)$. There exist $\alpha\in\mathbb C$ and a function $h$ holomorphic near zero with $h(0)=1$ such that $u(z)=z^\alpha h(z)$ solves the equation on a sufficiently small slit disc if and only if $p$ has at most a simple pole at zero, meaning that $z\mapsto zp(z)$ extends holomorphically across zero.

For this normalization the exponent is

$$\alpha=-\lim_{z\to0}zp(z).$$

The normalization is on $h$, not an initial value for the possibly multivalued power solution at zero.

## Depends on

- [Principal value of a complex power](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the power is evaluated with a fixed logarithm on the slit, while $h$ is holomorphic through the center.
- [Multiplicity of a pole](../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): for a germ meromorphic at zero the allowed pole order is at most one, including the removable case. The hypothesis here is extension of $zp(z)$, not a bound on this numerical multiplicity without meromorphicity.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar equation uses the complex derivative at punctured-disc points.

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): let $F$ be the holomorphic extension of $zp(z)$ and $r=F(0)$. The first divided difference of $F$ extends $p(z)-r/z$ to a holomorphic function $q$ at zero.
- `DifferentiableOn.isExactOn_ball`: the regular part $q$ is holomorphic on a small open disc centered at zero, so it has a primitive there. No value at the center is prescribed in this step.
- [Prescribing the value of a complex primitive](../cauchy-theory/contour-integrals-and-antiderivatives/prescribed-value-of-a-complex-primitive.md): given a primitive of the regular part $q$ on a small disc, choose $Q$ with $Q'=q$ there and $Q(0)=0$.
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the exponential $h=\exp(-Q)$ is the normalized factor for $\alpha=-r$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiating $\exp(\alpha\operatorname{Log}z)$ on the slit gives $(z^\alpha)'/z^\alpha=\alpha/z$.
- [Logarithmic derivative of a product](../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/logarithmic-derivative-of-a-product.md): logarithmic differentiation of the nonzero factors gives $p(z)=-\alpha/z-h^{\prime}(z)/h(z)$.
- [Is Unit iff eval At Zero ne zero](../several-complex-variables/rings-of-convergent-power-series/is-unit-iff-eval-at-zero-ne-zero.md): since $h(0)=1$, its one-variable holomorphic germ has a holomorphic inverse. Thus $h'/h$ is holomorphic on a smaller disc containing zero.
- [Identity theorem for holomorphic maps](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the two sides coincide on the slit and are holomorphic on the smaller punctured disc. Thus the identity holds throughout that punctured disc and multiplying by $z$ gives the claimed extension and limit.

## Expansion

Link the disc existence theorem `DifferentiableOn.isExactOn_ball` for the regular part $q$: holomorphy on the disc gives a primitive there, before prescribing its value at the center. This is the existence step in Teschl's proof of Lemma 4.4, p. 117.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=128), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.2, Lemma 4.4, (4.28)–(4.29) and proof, printed p. 117 (existence criterion and exponent).
- Pinned Mathlib: [a holomorphic function on a disc has a primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/HasPrimitives.lean#L291-L295 "DifferentiableOn.isExactOn_ball") and [logarithmic differentiation of a product with nonzero factors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LogDeriv.lean#L82-L86 "logDeriv_mul").
