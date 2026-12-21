# Exterior logarithmic Neumann kernel

Let $u$ be harmonic on $r>a>0$, tend to zero at infinity, and have continuous increasing-radius derivative trace $h$ of zero mean on $r=a$. For $r>a$, its values are given by

$$u(r,\theta)=\frac{a}{2\pi}\int_0^{2\pi}\log\!\left(\frac{a^2-2ar\cos(\theta-\phi)+r^2}{r^2}\right)h(\phi)\,d\phi.$$

The denominator inside the logarithm is $r^2$; in particular the logarithm tends to zero at infinity. The displayed prefactor corresponds to the stated radial derivative on the inner circle.

## Depends on

- [Increasing-radius derivative on a circle](increasing-radius-derivative-on-a-circle.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Fourier weights for the radial Neumann response](fourier-weights-for-the-radial-neumann-response.md)
- [Closed form of $\sum u^n/(n+1)$ for complex $u$ in the unit disc](../../../complex-analysis/analytic-function-spaces/dirichlet-space/has-sum-div-succ-pow-complex.md): multiply by $z=(a/r)e^{i(\theta-\phi)}$, which has modulus less than one.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the real part of the principal logarithm of $1-z$ is $\log|1-z|$.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the angle-difference identity combines the products of cosines and sines.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=242), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.1, (6.5.4), (6.5.6), (6.5.8)–(6.5.9), pp. 230–232, using the bounded exterior expansion (6.4.11), pp. 227, 231. The logarithmic summation is worked for the interior kernel on p. 231; p. 232 gives the exterior coefficients and the resulting kernel.
