# Path integral construction of a square root away from zeros and poles

Let $D\subseteq\mathbb C$ be a simply connected domain. Suppose $f$ is meromorphic on $D$ (holomorphic except for isolated poles), is not identically zero, and all its zeros and poles have even order. Let $U$ be $D$ with these zeros and poles removed, and choose $z_0\in U$ and $c_0\in\mathbb C$ such that $\exp(2c_0)=f(z_0)$.

For every $z\in U$, the following value is independent of the piecewise continuously differentiable path $\gamma$ in $U$ from $z_0$ to $z$:

$$
g(z)=\exp\!\left(c_0+\frac12\int_\gamma\frac{f'(\zeta)}{f(\zeta)}\,d\zeta\right).
$$

It defines a holomorphic function on $U$ satisfying $g(z)^2=f(z)$ there. The logarithmic derivative in the integral is the ordinary quotient $f'/f$ on $U$. A path here is continuous with a finite subdivision into continuously differentiable pieces; the contour integral sums the oriented parameter integrals of $(f'/f)(\gamma(t))\gamma'(t)$ over those pieces.

## Depends on

- [Is Plane Domain](../../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md): the underlying open connected subset of the complex plane.
- [Simply connected space](../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): every closed path in the domain is null-homotopic.
- [Meromorphic functions in the unit disc](../../../geometric-function-theory/collingwood-s-problem-on-asymptotic-values/is-meromorphic-in-disc.md): meromorphicity is local on discs, with isolated poles.
- [Multiplicity of a root of $f = w$](../../../entire-functions/tur-n-s-three-value-problem/root-mult.md): the order at a zero counts its multiplicity.
- [Multiplicity of a pole](../../../entire-functions/tur-n-s-three-value-problem/pole-mult.md): the order of a pole is its multiplicity as a pole.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the paths have prescribed initial and terminal points.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each smooth piece uses the oriented parameter integral.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the numerator of the logarithmic derivative is the complex derivative.

## Proof depends on

- [Exponential sheaf sequence and the first Chern class](../../../../../AlgebraicGeometry/hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md): the scalar exponential has kernel $2\pi i\mathbb Z$, so changes of the half-integral by these periods leave $g$ unchanged; this does not require a logarithm of $f$ on all of $U$.
- [Winding numbers vanish near infinity](../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): the nonzero winding region of a comparison loop is bounded; simple connectivity of $D$ makes the winding zero off $D$.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): on a small closed disc in the complement the logarithmic derivative has a convergent power series.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): a local primitive computes the integral over the final straight segment.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the exponential of the local primitive.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): after differentiating $g^2/f$, its two real components are constant along each smooth path piece, so the initial value determines the quotient on the complement.

## Expansion

Attach piecewise smooth path connectivity after deletion of the locally finite divisor, the signed-order argument principle for arbitrary comparison loops giving $4\pi i\mathbb Z$ periods (pp. 79–80, 101), and the termwise local primitive of $f'/f$ on the small disc used on p. 102.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.5, “Square Roots of Meromorphic Functions”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=16), proof of Theorem 9.14, equal exponentials for paths with the same endpoints and the definition of $g$, printed p. 101; its logarithmic derivative and the identity $g^2=f$, pp. 102–103.
- The same course, [§7.8, Theorem 7.12](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S7_0708.pdf#page=9), the signed-order argument principle, printed pp. 79–80.

## Related topics

- [Argument principle for a simple closed curve](../argument-principle.md): for a positively oriented simple closed curve the normalized logarithmic-derivative integral counts zeros minus poles; the period calculation here also allows nonsimple paths.
