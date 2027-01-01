# Convexity in logarithmic radii for invariant plurisubharmonic functions

Let $n\ge 1$ and let $U\subseteq\mathbb C^n$ be a Reinhardt domain. Suppose $u:U\to\mathbb R$ is continuous and plurisubharmonic and depends only on the coordinate moduli. Write $E(x)=(e^{x_1},\ldots,e^{x_n})$ for $x\in\mathbb R^n$ and set

$$
D=\{x\in\mathbb R^n:E(x)\in U\},\qquad f(x)=u(E(x))\quad(x\in D).
$$

On every segment $[x,y]$ contained in $D$, the function $f$ is convex:

$$
f((1-t)x+ty)\le (1-t)f(x)+t f(y)\qquad(0\le t\le 1).
$$

Neither completeness of $U$ nor convexity of $D$ is assumed.

## Depends on

- [Complete Reinhardt domain](complete-reinhardt-domain.md): invariance of $U$ under coordinate rotations.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): continuity and the complex-line submean inequality.
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the inverse of the real exponential on positive radii.
- [A segment in an affine space](../../../../convex-analysis-and-variations/convex-sets-hulls-and-combinations/segments-and-betweenness-in-affine-spaces/a-segment-in-an-affine-space.md)

## Proof depends on

- [Radial mollification gives a smooth plurisubharmonic majorant](../../complex-hessian/smooth-majorants-of-plurisubharmonic-functions/radial-mollification-preserves-the-complex-line-submean-inequality.md): smooth plurisubharmonic regularisations on inner open sets.
- [A C² plurisubharmonic function has semipositive complex Hessian](../../complex-hessian/line-tests-for-plurisubharmonicity/plurisubharmonic-implies-semipositive-hessian.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Modulus of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [The Wirtinger chain rule through several complex coordinates](../../wirtinger-derivatives-and-the-cauchy-green-trans/wirtinger-chain-rule-through-several-complex-coordinates.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the relation between secant slopes and derivatives.

## Expansion

- Preservation of coordinate rotation invariance by radial mollification.
- Pointwise convergence of mollifications of continuous functions on open sets.
- The complex Hessian formula for the pullback of a smooth function along a holomorphic curve.

## Sources

- The convexity assertion is derived here. For the Reinhardt and complex-line conventions only: [Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.5 (2026, §1.2, p. 25; §2.4, Definition 2.4.8, pp. 83–84)][lebl2026scv] (not read; unverified).

[lebl2026scv]: https://www.jirka.org/scv/scv.pdf
