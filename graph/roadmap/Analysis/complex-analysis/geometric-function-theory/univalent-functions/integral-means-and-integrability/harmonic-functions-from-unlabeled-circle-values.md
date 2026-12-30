# Harmonic functions from unlabeled circle values

Let $u$ be real harmonic on the open unit disc with $\nabla u(0)\ne0$. For each measured $0<r<1$ the record is the probability law of $u(re^{i\Theta})$ when $\Theta$ is uniform on the circle. Radii are labeled; no angle labels, not even correspondences between points on different circles, are known. Exact laws at a set of radii accumulating at zero or at a point of $(0,1)$ determine $u$ up to **one common rotation or reflection of the argument**. These symmetries always preserve the record. The result uses no injectivity, boundedness on the whole disc, or boundary values at radius one.

For real harmonic polynomials of degree at most $n\ge1$ with the same noncritical-center hypothesis, it suffices to know the ordinary angular moments of orders $1,\ldots,n+1$, rather than the full laws. One may measure all these moments at any $\lfloor n(n+1)/2\rfloor$ distinct positive radii below one. This radius count is sufficient, not asserted necessary. The highest moment order **is sharp**: even at every radius the first $n$ moments need not determine a degree-$n$ polynomial up to those symmetries.

## Depends on

- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonic functions on the disc, including harmonic polynomials.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../../../potential-theory/exists-differentiable-on-re-eq-of-harmon.md): a harmonic function on the disc is the real part of a holomorphic function, unique up to an additive imaginary constant.
- [Complex differentiability implies the Cauchy–Riemann equations](../../../cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md): the Cauchy–Riemann equations, giving $f'(0)=u_x(0)-i\,u_y(0)$.
- [Mean value property of holomorphic functions](../../../cauchy-theory/cauchy-integral-theorem-and-formula/mean-value-property-on-circles.md): the mean value of a holomorphic function over a circle is its value at the centre.
- [Taylor series of a holomorphic function on an open disc](../../../cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md): a holomorphic function on an open disc is the sum of its Taylor series there.
- [Cauchy's estimate for derivatives](../../../cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md): Cauchy's estimate for the derivatives of a bounded holomorphic function on a disc.
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): Parseval's identity on the circle.
- [Parseval’s identity for a Hilbert basis](../../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): Parseval's identity for a Hilbert basis, for the mixed means $\int f^j\,\overline{f^{k-j}}$.
- [Binomial theorem in a commutative semiring](../../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md): the binomial theorem.
- [The convolution sum gives the product of two sums](../../../../sequences-and-series/convergence/convergence-tests/cauchy-product-of-absolutely-summable-series/the-convolution-sum-gives-the-product-of-two-sum.md): the Cauchy product of absolutely summable series, for the Taylor coefficients of $f^j$.
- [Termwise differentiation of a complex power series on a disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/termwise-differentiation-on-a-disc.md): a convergent power series is holomorphic on its disc, with termwise derivatives.
- The integral against an image measure is the integral of the composite (Mathlib, `MeasureTheory.integral_map`).
- [Normalized Haar measure on the additive circle](../../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md): the normalized circle measure is invariant under translation, so rotations preserve the record.
- [Haar measure of a dilate](../../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md): at scale $-1$, Lebesgue measure on the angle line is invariant under $\theta\mapsto-\theta$, which with periodicity gives reflection invariance of the circle measure.
- [Identity theorem for agreement on a sequence](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): holomorphic functions agreeing on a sequence with an accumulation point agree.
- [Functions that agree near a point have the same power series there](../../../analytic-function-spaces/analytic-continuation-and-monodromy/power-series-of-agreeing-functions-are-equal.md): functions agreeing near a point have the same power series there.
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): a polynomial of degree less than $|S|$ is determined by its values at $|S|$ distinct nodes.
- A real polynomial of degree at most $n$ in $(x,y)$, restricted to a circle centred at the origin, is a trigonometric polynomial of degree at most $n$ (plain text).

## Expansion

- Check the polar harmonic equation, the separated angular modes and the regular disc expansion against Victor Ivrii, *Partial Differential Equations*, §6.4.1, (6.4.1), (6.4.3)–(6.4.10), pp. 226–227.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, PDF build dated 28 January 2026 (title page © 2026; read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.10), printed pp. 226–227, for the polar harmonic equation, separated angular modes and regular disc expansion; §1.4.3, Example 1.4.7, (1.4.14)–(1.4.15), printed p. 19, for Cauchy–Riemann and harmonicity of the components. The identification from unlabeled values, coefficient recursion, sharp moment order and finite radius count are deductions here.

The main result is derived here.
