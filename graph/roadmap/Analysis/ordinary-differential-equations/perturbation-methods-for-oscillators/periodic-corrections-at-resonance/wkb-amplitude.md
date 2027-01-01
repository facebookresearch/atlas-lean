# WKB amplitude for a slowly varying frequency

In $y''+\omega(\varepsilon t)^2y=0$ take $\varepsilon>0$, slow time $s=\varepsilon t$ and fast phase $\theta=\varepsilon^{-1}\int_0^s\omega(r)\,dr$. Let $I$ be an open interval containing zero, $\omega:I\to(0,\infty)$ and $A:I\to\mathbb C$ both $C^1$. The leading profile is

$$
Y(\theta,s)=A(s)e^{i\theta}+\overline{A(s)}e^{-i\theta},
$$

with $i^2=-1$ and the bar denoting complex conjugation. In the profile equations the two arguments are independent.

For each $s\in I$ consider the first WKB correction equation for $u:\mathbb R\to\mathbb R$, with primes on $u$ denoting phase derivatives:

$$
\omega(s)^2\bigl(u''(\theta)+u(\theta)\bigr)
+2\omega(s)\partial_\theta\partial_sY(\theta,s)
+\omega'(s)\partial_\theta Y(\theta,s)=0.
$$

There is a $2\pi$-periodic $C^2$ solution at every $s$ if and only if

$$
2\omega(s)A'(s)+\omega'(s)A(s)=0\qquad(s\in I).
$$

Under this condition $\omega(s)|A(s)|^2$ is constant on $I$. This assertion concerns the leading profile, not an exact invariant of the original oscillator.

## Depends on

- [Scalar linear differential equations](../../linear-systems-and-fundamental-matrices/duhamel-s-formula/scalar-linear-ordinary-differential-equation.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Complex exponential in real coordinates](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Periodic solvability of the resonantly forced oscillator](periodic-solvability.md)
- [Orthonormality of the circle characters](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- [Derivative of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Constancy for zero derivative on an interval](../../linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=13), University of California, Davis, Spring 2004, Chapter 5, §5.4, pp. 84–86 (phase, first correction, amplitude equation and invariant).
