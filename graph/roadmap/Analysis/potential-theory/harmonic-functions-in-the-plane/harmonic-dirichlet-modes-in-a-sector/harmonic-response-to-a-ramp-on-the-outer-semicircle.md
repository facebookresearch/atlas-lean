# Harmonic response to a ramp on the outer semicircle

The following series converges locally uniformly for $1\le r<2$, $0\le\theta\le\pi$. Its sum is harmonic in the open upper half-annulus, tends to zero on the open inner arc and open radial edges, and tends to $\pi-\theta$ on the open outer arc:

$$u(r,\theta)=\sum_{n=1}^{\infty}\frac{2(r^n-r^{-n})}{n(2^n-2^{-n})}\sin(n\theta).$$

The outer value is prescribed for $0<\theta<\pi$ only. The formula makes no assertion of continuity at the corner $(r,\theta)=(2,0)$.

## Depends on

- [Zero-edge Dirichlet data in a sector](zero-edge-dirichlet-data-in-a-sector.md)

## Proof depends on

- [Separated harmonic expansion on a sector](separated-harmonic-expansion-on-a-sector.md)
- [Matching two circular arcs of a half-annulus](matching-two-circular-arcs-of-a-half-annulus.md)
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): identifies the sum of the boundary sine series on the open arc, not the limit of the interior harmonic series as $r\uparrow2$.
- [Fourier sine series of the semicircle ramp](fourier-sine-series-of-the-semicircle-ramp.md): identifies the unweighted angular series on the open outer arc.

## Expansion


The Fourier sine series of the semicircle ramp identifies the unweighted boundary series on the open outer arc. Still to justify are termwise differentiation on compact subsets of the open half-annulus and passage from the radially weighted interior series to the boundary value as the point approaches the open outer arc.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=243), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, Example 6.5.1, pp. 233–234, including the open half-ring, the boundary values and the final series; the open-edge convention in (6.5.11)–(6.5.12), p. 232. For pointwise convergence of the angular Fourier series at a continuity point see §4.4.3, Theorem 4.4.3, p. 155; this is not itself the radial trace argument.
