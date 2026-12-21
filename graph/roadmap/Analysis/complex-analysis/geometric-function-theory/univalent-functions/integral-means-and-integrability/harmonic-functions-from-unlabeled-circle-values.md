# Harmonic functions from unlabeled circle values

Let $u$ be real harmonic on the open unit disc with $\nabla u(0)\ne0$. For each measured $0<r<1$ the record is the probability law of $u(re^{i\Theta})$ when $\Theta$ is uniform on the circle. Radii are labeled; no angle labels, not even correspondences between points on different circles, are known. Exact laws at a set of radii accumulating at zero or at a point of $(0,1)$ determine $u$ up to **one common rotation or reflection of the argument**. These symmetries always preserve the record. The result uses no injectivity, boundedness on the whole disc, or boundary values at radius one.

For real harmonic polynomials of degree at most $n\ge1$ with the same noncritical-center hypothesis, it suffices to know the ordinary angular moments of orders $1,\ldots,n+1$, rather than the full laws. One may measure all these moments at any $\lfloor n(n+1)/2\rfloor$ distinct positive radii below one. This radius count is sufficient, not asserted necessary. The highest moment order **is sharp**: even at every radius the first $n$ moments need not determine a degree-$n$ polynomial up to those symmetries.

## Depends on

- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonic functions on the disc, including harmonic polynomials.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../../../potential-theory/exists-differentiable-on-re-eq-of-harmon.md): the holomorphic lift $f$ with $u=u(0)+\operatorname{Re}f$ and $f(0)=0$.
- [Harmonic conjugate](../../../../potential-theory/harmonic-functions-in-the-plane/harmonic-conjugate.md): the imaginary part of that lift.
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): Parseval's identity on each interior circle, which turns the laws into integral means of $\exp(tf)$.
- [Cauchy's estimate for Taylor coefficients](../../../several-complex-variables/hartogs-theorem-on-separate-analyticity/norm-cauchy-coefficient-le.md): the coefficient bounds that justify extracting Taylor coefficients in $r^2$.
- [Identity theorem for agreement on a sequence](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): each moment curve is determined by its values at radii with an accumulation point.
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md): polynomial moment curves are recovered from finitely many radii.

## Expansion

- A holomorphic lift on the disc normalized at the origin.
- Parseval’s identity for the angular values on an interior circle.
- Cauchy bounds for extracting the Taylor coefficients of the exponential means.
- Uniqueness of the analytic moment curves from radii with an accumulation point.
- Interpolation of polynomial moment curves at distinct squared radii.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, PDF build dated 28 January 2026 (title page © 2026; read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.10), printed pp. 226–227, for the polar harmonic equation, separated angular modes and regular disc expansion; §1.4.3, Example 1.4.7, (1.4.14)–(1.4.15), printed p. 19, for Cauchy–Riemann and harmonicity of the components. The identification from unlabeled values, coefficient recursion, sharp moment order and finite radius count are deductions here.

The main result is derived here.
