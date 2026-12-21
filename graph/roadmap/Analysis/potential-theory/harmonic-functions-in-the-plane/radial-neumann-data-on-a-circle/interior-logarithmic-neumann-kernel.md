# Interior logarithmic Neumann kernel

Let $u$ be harmonic in the disk of radius $a>0$, regular at the center, with zero disk integral and continuous radial derivative trace $h$ of zero mean on its boundary. For $0\le r<a$, its values are given by

$$u(r,\theta)=-\frac{a}{2\pi}\int_0^{2\pi}\log\!\left(\frac{a^2-2ar\cos(\theta-\phi)+r^2}{a^2}\right)h(\phi)\,d\phi.$$

The measure of integration here is the angular differential $d\phi$, not the arc-length differential $a\,d\phi$.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Increasing-radius derivative on a circle](increasing-radius-derivative-on-a-circle.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Fourier weights for the radial Neumann response](fourier-weights-for-the-radial-neumann-response.md)
- [Closed form of $\sum u^n/(n+1)$ for complex $u$ in the unit disc](../../../complex-analysis/analytic-function-spaces/dirichlet-space/has-sum-div-succ-pow-complex.md): multiply the series by its argument $z=(r/a)e^{i(\theta-\phi)}$; at $r=0$ every nonconstant term vanishes.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the real part of the principal logarithm of $1-z$ is $\log|1-z|$.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the angle-difference identity combines the products of cosines and sines.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=241), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.1, (6.5.1)–(6.5.7), pp. 230–231; summation of the logarithmic series between (6.5.6) and (6.5.7).
