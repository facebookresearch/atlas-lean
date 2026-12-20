# Angular coefficient integral for the slit-disk correction

For $0<r<1$, $-\pi<\theta<\pi$, with equal cut-face values $1-r$ at $\theta=\pm\pi$ and zero outer-circle value, use the lift $u=1+r\cos\theta+w$ and the even separated modes $r^{n+1/2}\cos((n+1/2)\theta)$ for $w$. The coefficient attached to the cosine with this sign is

$$A_n=-\frac2\pi\int_0^\pi (1+\cos\theta)\cos((n+1/2)\theta)\,d\theta,\qquad n=0,1,2,\ldots.$$

The half-interval integral uses the even circle datum; it is not a Fourier coefficient from an integer-frequency periodic expansion.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Affine lift of equal data on the two slit faces](affine-lift-of-equal-data-on-the-two-slit-faces.md): the function projected on the outer circle is $-1-\cos\theta$.
- [Half-integer cosine modes for the lifted slit data](half-integer-cosine-modes-for-the-lifted-slit-data.md)
- [Orthonormality of the sine basis on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): after rescaling the angular sine basis to $(-\pi,\pi)$, each surviving unnormalized cosine has squared norm $\pi$. Symmetry doubles the projection integral over $(0,\pi)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=245), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, Example 6.5.2, first (integral) formula for the coefficients on p. 235, with the mode convention at the end of p. 234.
