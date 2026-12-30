# Half-integer cosine modes for the lifted slit data

On $0<r<1$, $-\pi<\theta<\pi$, consider the Fourier solution with zero traces at $\theta=\pm\pi$ and circle data $g(\theta)=-1-\cos\theta$. For this solution, the angular Dirichlet eigenfunctions are $\sin(m(\theta+\pi)/2)$, $m=1,2,\ldots$, with angular eigenvalues $m^2/4$. They are even in $\theta$ for odd $m$ and odd for even $m$. Only the former contribute to the expansion of the given even datum. Absorbing each angular sign into its coefficient, the separated expansion selecting the bounded radial branch at the tip is

$$w(r,\theta)=\sum_{n=0}^\infty A_n r^{n+1/2}\cos((n+1/2)\theta).$$

These are separated harmonic terms on the slit disk; periodic matching of the two cut faces is not imposed.

## Depends on

- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on


- [Affine lift of equal data on the two slit faces](affine-lift-of-equal-data-on-the-two-slit-faces.md): the two homogeneous edge conditions give the Dirichlet angular problem, and the remaining outer datum is even.
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): translate and scale the angular interval to length $\pi$ to get the allowed positive angular frequencies.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): matching the left-end derivative fixes the angular sine multiple uniquely. For a positive angular frequency $k=m/2$, the radial Euler equation becomes $Y''=k^2Y$ for $Y(s)=R(e^s)$. The independent solutions $e^{ks},e^{-ks}$ span the solutions by initial-value uniqueness on compact intervals. Hence the radial factors are $r^k,r^{-k}$; boundedness at zero discards the second.
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the real sine basis on the unit interval to the cut angular interval; the projections of an even datum on its odd modes vanish.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): for the angular projection coefficients of this particular $g$, two integrations by parts give a summable majorant proportional to $(n+1/2)^{-2}$. The boundary terms vanish since $g(\pi)=0$, $\sin(0)=0$, and $g'(0)=g'(\pi)=0$. The angular series therefore has a continuous sum; by completeness of the rescaled sine basis it equals $g$ in $L^2$, hence everywhere by continuity. Multiplying the coefficients by $r^{n+1/2}$ preserves the majorant for $0\le r\le1$.
- [Interchange of limits and derivatives at interior points](../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): on compact polar rectangles with $0<r_0\le r\le r_1<1$, derivatives through second order are bounded by a polynomial in $n$ times $r_1^n$ with a rectangle-dependent constant. Apply the M-test and differentiate the partial sums along the coordinate slices. No differentiation at the tip or at the boundary is required.
- [The planar Laplacian in polar coordinates](../../poisson-integral-formula-on-a-disc/fourier-separation/planar-laplacian-in-polar-coordinates.md)
- [Radial Euler equation for a separated slit-disk mode](radial-euler-equation-for-a-slit-mode.md)

## Sources


- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=244), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, (6.5.10)–(6.5.14), pp. 232–233, and Example 6.5.2 after the affine reduction, p. 234; §4.1.2, Proposition 4.1.1, (4.1.9)–(4.1.10), p. 129. See also §6.4, (6.4.3) and (6.4.8), p. 227, for the radial power substitution. For the convergence check, pinned Mathlib supplies [integration by parts on an interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L108-L116).
- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346 textbook, 7 June 2021 snapshot (PDF © 2026), https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf, §6.3.1, (6.3.3), p. 219.

