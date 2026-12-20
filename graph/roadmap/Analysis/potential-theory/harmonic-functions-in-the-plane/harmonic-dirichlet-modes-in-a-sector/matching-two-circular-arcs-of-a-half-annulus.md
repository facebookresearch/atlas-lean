# Matching two circular arcs of a half-annulus

Consider the zero-edge Dirichlet problem on $1<r<2$, $0<\theta<\pi$, with zero values on the open inner arc and $\pi-\theta$ on the open outer arc. Assume the traces converge in $L^2(0,\pi)$ to those two profiles as $r\downarrow1$ and $r\uparrow2$, respectively. Write the radial factor of the $n$-th sine mode as $A_nr^n+B_nr^{-n}$ for $n\ge1$. The two arcs give

$$A_n+B_n=0,\qquad 2^nA_n+2^{-n}B_n=\frac2\pi\int_0^\pi(\pi-\phi)\sin(n\phi)\,d\phi=\frac2n.$$

Thus $A_n=-B_n=2/[n(2^n-2^{-n})]$. The coefficients come from a sine expansion on the half-circle, not a periodic expansion of the ramp on the full circle.

## Depends on

- [Zero-edge Dirichlet data in a sector](zero-edge-dirichlet-data-in-a-sector.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Separated harmonic expansion on a sector](separated-harmonic-expansion-on-a-sector.md)
- [Orthonormality of the sine basis on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): after rescaling to $(0,\pi)$ the squared sine norm is $\pi/2$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): a calculus input for checking the coefficient integral evaluated on p. 234; the example gives its value without displaying a primitive.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=243), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, Example 6.5.1, p. 233 (the pair of boundary equations) and p. 234 (projection and coefficients); half-range sine coefficients in §4.5.3, (4.5.10)–(4.5.12), p. 159.
