# Energy conservation and zero-data uniqueness for abstract waves

Let $A$ be a nonpositive self-adjoint operator on a complex Hilbert space $H$, with inner product linear in the second variable, and let $B=(-A)^{1/2}$ be the nonnegative self-adjoint square root given by the spectral calculus. Take an open time interval $I$, a time $s\in I$, and a continuous force $f:I\to H$. Suppose $u\in C^1(I;H)$ solves $u''=Au+f$ in the following tested sense: for every $h\in D(A)$ the scalar function $\langle h,u(t)\rangle$ is twice differentiable and

$$
 \frac{d^2}{dt^2}\langle h,u(t)\rangle=\langle Ah,u(t)\rangle+\langle h,f(t)\rangle.
$$

If $u(s)\in D(B)$, then $u(t)\in D(B)$ throughout $I$, $Bu:I\to H$ is continuous, and the exact work balance is

$$
 E(t)=E(s)+\int_s^t\operatorname{Re}\langle u'(r),f(r)\rangle\,dr,\qquad E(t)=\tfrac12\big(\|u'(t)\|^2+\|Bu(t)\|^2\big).
$$

In particular, for $u''=Au$ the energy is constant and a solution with zero initial displacement and velocity vanishes identically. Two solutions of the tested equation with the same force and the same initial displacement and velocity coincide. No spectral gap or injectivity of $B$ is needed; nor is a time derivative of $Bu$ assumed to exist.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the space $H$.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the self-adjoint operator $A$ and its domain $D(A)$.
- [Sine propagator for an abstract wave equation](abstract-wave-sine-propagator.md): the notation $B=\sqrt{-A}$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the square root $B$ and its domain $D(B)$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity of $f$, $u$, $u'$ and $Bu$.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative $u'$ and the scalar derivatives.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the integral $\int_s^t$, also for $t<s$.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Related topics

- [Duhamel formula for a forced wave equation in Hilbert space](duhamel-formula-for-the-forced-abstract-wave-equation.md): constructs a zero-data solution for graph-continuous forcing. Any other solution with the same data and force in the tested class must agree with it.

## Expansion

A good expansion links:

- the spectral domain and norm formula: $x\in D(B)$ exactly when $\int\lambda^2\,d\mu_x(\lambda)<\infty$, and then $\|Bx\|^2=\int\lambda^2\,d\mu_x$, where $\mu_x$ is the spectral measure of $B$ at $x$ (Teschl, Theorem 3.2, (3.29)–(3.30), printed p. 104);
- the fundamental theorem of calculus for a continuously differentiable scalar function on an interval;
- the integral of a continuous Hilbert-valued function on a compact interval commutes with bounded linear functionals;
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md);
- Dini's theorem: a nondecreasing sequence of continuous real functions converging pointwise to a continuous function on a compact set converges uniformly;
- a continuously differentiable function from an interval into a normed space with zero derivative is constant.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149, for the abstract wave equation and its notation (the operator called $H$ in (5.8) is $-A$ here); Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral domain and norm formula used for $D(B)$. Problem 5.4, printed pp. 149–150, asks for energy conservation in the unforced case with trivial kernel. It does not supply persistence of the form domain, the forced work identity or uniqueness for the tested solution class. The main result is derived here.
