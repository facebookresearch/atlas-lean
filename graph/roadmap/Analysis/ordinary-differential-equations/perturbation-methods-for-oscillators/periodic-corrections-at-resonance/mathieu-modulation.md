# Multiple scales for Mathieu’s equation

For the equation $y''+(1+\varepsilon\delta+\varepsilon\cos 2t)y=0$ with real $\varepsilon,\delta$, take fast time $t$ and slow time $s=\varepsilon t$. In the coefficient equations treat $t$ and $s$ as independent. Let $I$ be an open real interval and $A:I\to\mathbb C$ be $C^1$. Write

$$
Y(t,s)=A(s)e^{it}+\overline{A(s)}e^{-it},
$$

where $i^2=-1$ and the bar denotes complex conjugation. At each fixed $s\in I$, the first correction equation for a real $C^2$ function $u$ of $t$ is

$$
u''(t)+u(t)=-2\partial_t\partial_s Y(t,s)-(\delta+\cos 2t)Y(t,s).
$$

This equation admits a $2\pi$-periodic solution for every $s\in I$ if and only if

$$
2iA'(s)+\delta A(s)+\tfrac12\overline{A(s)}=0\qquad(s\in I).
$$

The periodicity requirement is on the correction in fast time, not on solutions of Mathieu’s equation.

## Depends on

- [Scalar linear differential equations](../../linear-systems-and-fundamental-matrices/duhamel-s-formula/scalar-linear-ordinary-differential-equation.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
- [Complex exponential in real coordinates](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Periodic solvability of the resonantly forced oscillator](periodic-solvability.md)
- [Orthonormality of the circle characters](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- [Derivative of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=8), University of California, Davis, Spring 2004, Chapter 5, §5.2, pp. 79–80 (forcing frequency two, correction equation and complex amplitude condition).
