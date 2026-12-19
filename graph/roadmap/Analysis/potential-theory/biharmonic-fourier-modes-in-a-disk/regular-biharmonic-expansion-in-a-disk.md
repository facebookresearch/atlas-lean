# Two regular radial powers in each angular mode

For the biharmonic disk problem regular at its center, the separated Fourier expansion has the form

$$u(r,\theta)=\sum_{n\in\mathbb Z}(A_n r^{|n|}+B_n r^{|n|+2})e^{in\theta}.$$

The two regular radial factors in the constant angular mode are $1$ and $r^2$. The value and radial derivative on $r=a$ determine the pair of coefficients for each angular frequency. This is the form of the expansion for a regular solution, not an existence assertion for arbitrary boundary functions.

## Depends on

- [Biharmonic value and slope data on a circle](biharmonic-value-and-slope-data-on-a-circle.md)
- [Exponential characters are continuous](../../harmonic-analysis/fourier-series/exp-char-continuous.md)
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Negative powers and logarithmic terms at the center of a biharmonic disk](singular-branches-of-a-biharmonic-mode.md)
- [Fourier coefficient on the additive circle](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md): period $2\pi$ for the traces.

## Proof depends on

- [Radial equation for a biharmonic angular mode](radial-equation-for-a-biharmonic-angular-mode.md): reduction of the biharmonic equation to the radial equation for each frequency.
- [Indicial powers for the biharmonic mode](indicial-powers-for-the-biharmonic-mode.md): the possible radial powers, with multiplicity.
- [Negative powers and logarithmic terms at the center of a biharmonic disk](singular-branches-of-a-biharmonic-mode.md): regularity at the center excludes the negative powers and the logarithmic terms at repeated roots.
- [Separated harmonic modes bounded at the center of the disc](../poisson-integral-formula-on-a-disc/fourier-separation/separated-modes-bounded-at-the-center.md): the radial families for the harmonic Laplacian of the solution and for the homogeneous part of each mode.
- [Fourier coefficients of a constant on a circle](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/fourier-coefficients-of-a-constant.md): the center has a single value independent of angle, including when testing the nonzero frequencies $n=\pm2$.
- [Fourier coefficient bounded by the sup norm on a period](../../harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/norm-fourier-coeff-on-le-of-bound.md): passage to the center on shrinking circles.
- [Orthonormality of the circle characters](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md): projection onto a single angular frequency.
- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): the radial derivative at $a>0$.
- [Uniform convergence of the Fourier series of a $C^1$ periodic function](../../harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/has-sum-fourier-series-of-has-deriv-at.md): summation to the angular trace on each fixed circle $0<r<a$, with period $2\pi$.
- [Injectivity of the Fourier-coefficient map](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/fourier-coeff-injective.md): uniqueness of continuous traces from their coefficients.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=254), University of Toronto APM346, 7 June 2021 snapshot (preface, p. v; PDF © 2026, read 19 December 2026), §6.B, Example 6.B.3, p. 244, boundary data (6.B.20)–(6.B.21), expansion (6.B.24) and the sentence on coefficient recovery. Compare Remark 6.B.1(a), p. 245, for the annulus.
- Jie Shen, [*Efficient Spectral-Galerkin Methods III: Polar and Cylindrical Geometries*](https://www.math.purdue.edu/~shen7/pub/Polar.pdf#page=2), SIAM J. Sci. Comput. 18 (1997), 1583–1604, §2, (2.5)–(2.7), p. 1584, for the vanishing of nonconstant angular coefficients at the pole in sine and cosine notation.
