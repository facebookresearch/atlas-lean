# Interior logarithmic Neumann kernel

On the circle $r=a>0$ prescribe a continuous real radial derivative $h$ with $\int_0^{2\pi}h(\phi)\,d\phi=0$. The harmonic solution regular at the center and normalized by zero integral over the disk is given, for $0\le r<a$, by

$$u(r,\theta)=-\frac{a}{2\pi}\int_0^{2\pi}\log\!\left(\frac{a^2-2ar\cos(\theta-\phi)+r^2}{a^2}\right)h(\phi)\,d\phi.$$

The measure of integration here is the angular differential $d\phi$, not the arc-length differential $a\,d\phi$.

## Depends on

- [Increasing-radius derivative on a circle](increasing-radius-derivative-on-a-circle.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Fourier weights for the radial Neumann response](fourier-weights-for-the-radial-neumann-response.md)
- [Closed form of $\sum u^n/(n+1)$ for complex $u$ in the unit disc](../../../complex-analysis/analytic-function-spaces/dirichlet-space/has-sum-div-succ-pow-complex.md): multiply the series by its argument $z=(r/a)e^{i(\theta-\phi)}$; at $r=0$ every nonconstant term vanishes.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): the real part of the principal logarithm of $1-z$ is $\log|1-z|$.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the real part of the circular mode is its cosine.
- [Boundary continuity of the Poisson extension](../../poisson-integral-formula-on-a-disc/tendsto-poisson-extension-nhds-within-cl.md): at $0<r<a$, termwise radial differentiation gives $a/r$ times the Poisson extension of the mean-zero datum at radius ratio $r/a$; it recovers $h$ continuously as $r\uparrow a$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=241), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.1, (6.5.1)–(6.5.7), pp. 230–231; summation of the logarithmic series between (6.5.6) and (6.5.7).
