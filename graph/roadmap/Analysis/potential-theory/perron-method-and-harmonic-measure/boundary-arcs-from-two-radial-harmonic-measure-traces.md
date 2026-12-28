# Boundary arcs from two radial harmonic measure traces

Let $E$ be an unknown measurable subset of the unit circle. At two labeled angles $0$ and $\alpha$, observe the radial traces $u_E(r,0)$ and $u_E(r,\alpha)$, $0<r<1$, where $u_E(r,\phi)$ is the Poisson integral of the indicator $\mathbf 1_E$ over the unit circle at $re^{i\phi}$, against normalized arclength $d\ell=dt/(2\pi)$. The first ray fixes the angular origin, and the orientation and the second direction are known. Sets are identified up to arclength-null sets. These are readings of a single fixed set, not extrema over rearrangements or a distribution of readings over a circle.

If $\alpha/\pi$ is irrational, the two traces determine every measurable $E$. If $\alpha/\pi=p/q$ in lowest terms, $q\ge1$, let $R$ be rotation by $2\alpha$ and $S$ reflection in the real axis. Almost every orbit of the group they generate has $2q$ points, comprising the two rotation classes of $t$ and $St$. The only freedom is the following: on any measurable collection of orbits on which $E$ contains *all* of one rotation class and *none* of the other, interchange those two classes. Leave every other orbit unchanged. This gives precisely all measurable sets with the same full traces, up to null sets.

Suppose instead that $E$ is known to be a union of at most $m$ arcs, $m\ge1$. Merge touching arcs and ignore endpoint conventions; empty and full circles are allowed. There is uniqueness for **every** such set if and only if the angle ratio is irrational or $q>m$. In that case the two center jets through order $m$ (values and radial derivatives at zero) suffice, even against competing boundary densities $0\le g\le1$ not assumed binary. Order $m-1$ is insufficient, even at fixed nontrivial arclength. At $q\le m$ even the two entire traces need not distinguish two $q$-arc sets.

## Depends on

- [Poisson integral](../poisson-integral-formula-on-a-disc/poisson-integral.md): $u_E$ is the Poisson integral of $\mathbf 1_E$; changing $E$ on an arclength-null set does not change it.

## Proof depends on

- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): identifies boundary densities whose Fourier coefficients agree.

## Expansion

- Recovery of complex Fourier coefficients from two radial Taylor series.
- Reflection orbits and the ambiguity of binary boundary data at a rational angle.
- A sign polynomial certifying a union of arcs from its low Fourier moments.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4, (6.4.9)–(6.4.10), printed p. 227, and (6.4.12)–(6.4.14), printed pp. 228–229, for the disk harmonic expansion and Poisson formula. The main result is derived here.
