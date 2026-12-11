# Half-integer cosine modes for the lifted slit data

For the slit-disk correction with zero cut-face values and circle data $-1-\cos\theta$, the angular Dirichlet eigenfunctions are $\sin(m(\theta+\pi)/2)$, $m=1,2,\ldots$, with angular eigenvalues $m^2/4$. They are even in $\theta$ for odd $m$ and odd for even $m$. Only the former contribute to the expansion of the given even datum. Absorbing each angular sign into its coefficient, the bounded-at-the-tip expansion is

$$w(r,\theta)=\sum_{n=0}^\infty A_n r^{n+1/2}\cos((n+1/2)\theta).$$

These are separated harmonic terms on the slit disk; periodic matching of the two cut faces is not imposed.

## Depends on

- [Affine lift of equal data on the two slit faces](affine-lift-of-equal-data-on-the-two-slit-faces.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../../ordinary-differential-equations/dirichlet-eigenvalues-eq-nat-sq.md): translate and scale the angular interval to length $\pi$ to get the allowed positive angular frequencies.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): with zero value at the left edge, matching the initial derivative by a sine multiple fixes the angular solution uniquely.
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the real sine basis on the unit interval to the cut angular interval; the projections of an even datum on its odd modes vanish.

## Expansion

Attach the polar Laplace expression (6.3.3), p. 219, and the two Euler radial branches for positive angular order in (6.5.13), p. 233, selecting the bounded one at the tip.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=244), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, (6.5.10)–(6.5.14), pp. 232–233, and Example 6.5.2 after the affine reduction, p. 234; §4.1.2, Proposition 4.1.1, (4.1.9)–(4.1.10), p. 129.
