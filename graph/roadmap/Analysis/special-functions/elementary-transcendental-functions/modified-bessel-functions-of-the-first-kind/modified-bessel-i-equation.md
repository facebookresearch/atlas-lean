# Modified Bessel equation and normalization at zero

Fix a real order $\nu\ge 0$. The series defining $I_\nu$ converges absolutely on the positive real axis. Its sum $y(x)=I_\nu(x)$ is twice continuously differentiable there and satisfies

$$
x^2 y''(x)+x y'(x)-(x^2+\nu^2)y(x)=0,
\qquad \lim_{x\downarrow 0}\frac{y(x)}{(x/2)^\nu}=\frac{1}{\Gamma(\nu+1)}.
$$

The primes denote derivatives in $x$ and $\Gamma$ is Euler's gamma function.

## Depends on

- [Modified Bessel series for nonnegative real order](modified-bessel-i-real-orders.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md)
- [Ratio test](../../../sequences-and-series/convergence/convergence-tests/a-geometric-ratio-bound-gives-cauchy-partial-sum/the-ratio-test-for-an-absolute-value.md)
- [Termwise derivatives of a real power series](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/has-sum-iterated-real-deriv-of-power-ser.md)

## Sources

- [F. W. J. Olver and L. C. Maximon, *Bessel Functions*, NIST Digital Library of Mathematical Functions, ch. 10, version 1.2.9 (2026-12-15), §10.25(i)–(ii), (10.25.1)–(10.25.2) and the principal branch there; §10.30(i), (10.30.1)][olverMaximonDLMF102026v129].

[olverMaximonDLMF102026v129]: https://dlmf.nist.gov/10
