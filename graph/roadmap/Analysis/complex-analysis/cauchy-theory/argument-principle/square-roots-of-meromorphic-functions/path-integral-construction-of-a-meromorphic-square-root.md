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
- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md)
- [Multiplicity of a root of $f = w$](../../../entire-functions/tur-n-s-three-value-problem/root-mult.md): the order at a zero counts its multiplicity.
- [Multiplicity of a pole](../../../entire-functions/tur-n-s-three-value-problem/pole-mult.md): the order of a pole is its multiplicity as a pole.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the paths have prescribed initial and terminal points.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each smooth piece uses the oriented parameter integral.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the numerator of the logarithmic derivative is the complex derivative.

## Proof depends on

- [Exterior winding characterizes simply connected plane domains](../../../geometric-function-theory/riemann-mapping-theorem/exterior-winding-characterizes-simply-connected-plane-domains.md): vanishing of winding outside the simply connected domain.
- [Fibres of the complex exponential](../../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md): the kernel of the complex exponential is $2\pi i\mathbb Z$.
- [Winding numbers vanish near infinity](../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): the nonzero winding region of a comparison loop is bounded; simple connectivity of $D$ makes the winding zero off $D$.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): on a small closed disc in the complement the logarithmic derivative has a convergent power series.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): a local primitive computes the integral over the final straight segment.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the exponential of the local primitive.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): after differentiating $g^2/f$, its two real components are constant along each smooth path piece, so the initial value determines the quotient on the complement.
- [Finite divisor support for a null-homologous cycle](finite-divisor-support-for-a-null-homologous-cycle.md): only finitely many zeros and poles contribute to the signed-order sum for a comparison loop.

## Expansion


The finite-support lemma localizes the signed-order sum for each comparison loop to the zeros and poles about which it has nonzero winding. It remains to show that points of $U$ can be joined by piecewise continuously differentiable paths in $U$, use the signed-order formula to show that comparison periods lie in $4\pi i\mathbb Z$, and compute the local primitive to verify holomorphy and the square identity.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.5, proof of Theorem 9.14, pp. 101–103](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=16), constructs the normalized root by exponentiating the half-integral, proves local holomorphy and obtains its square. The proof uses the logarithmic derivative $f'/f$ and compares paths with the same endpoints; its divisor is written as a finite list.
- Wilkins, [§7.8, Theorem 7.12, pp. 79–80](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S7_0708.pdf#page=9), gives the signed-order formula for that finite list. For a possibly infinite divisor, Jiří Lebl, [*Guide to Cultivating Complex Analysis*, v1.10, §5.4.1, Theorem 5.4.1 and discussion, pp. 136–137](https://www.jirka.org/ca/ca.pdf#page=136), explicitly notes that only finitely many zeros and poles have nonzero index for a null-homologous cycle. Proving this localization is posed as an exercise in Exercises 5.4.1–2, p. 138.

## Related topics

- [Argument principle for a simple closed curve](../argument-principle.md): for a positively oriented simple closed curve the normalized logarithmic-derivative integral counts zeros minus poles; the period calculation here also allows nonsimple paths.
