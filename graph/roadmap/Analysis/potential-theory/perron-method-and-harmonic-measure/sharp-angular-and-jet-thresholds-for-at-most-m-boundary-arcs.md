# Sharp angular and jet thresholds for at most m boundary arcs

Fix an integer $m\ge 1$. On the unit circle with normalized arclength $d\ell(t)=dt/(2\pi)$, let $E$ be a union of at most $m$ arcs. Merge touching arcs and ignore endpoint conventions. The empty and full circles are allowed, and equality is understood up to arclength-null sets.

For a measurable boundary density $0\le f\le 1$, write $u_f(r,\phi)$ for its Poisson integral at $re^{i\phi}$. Observe the two labeled radial traces of $u_{\mathbf 1_E}$ at angles $0$ and $\alpha$ for $0\lt r\lt 1$, with known origin and orientation. For each integer $d\ge 0$, the jet through order $d$ on a ray consists of the value and the first $d$ radial derivatives at $r=0$.

The full traces determine every such $E$ among unions of at most $m$ arcs if and only if $\alpha/\pi$ is irrational or $\alpha/\pi=p/q$ in lowest terms with $q>m$. For $1\le q\le m$, two distinct unions of $q$ arcs can have identical full traces.

In the uniqueness range, the two jets through order $m$ suffice even against arbitrary measurable densities $0\le g\le 1$: if these jets agree for $u_g$ and $u_{\mathbf 1_E}$, then $g=\mathbf 1_E$ almost everywhere.

Order $m-1$ does not suffice. For each prescribed normalized length $0\lt L\lt 1$ there are two distinct unions of $m$ arcs of that total length whose jets through order $m-1$ agree on both rays.

## Depends on

- [Poisson integral](../poisson-integral-formula-on-a-disc/poisson-integral.md)

## Proof depends on

- [Dihedral ambiguity of binary Poisson traces on two rays](dihedral-ambiguity-of-binary-poisson-traces-on-two-rays.md), for the full-trace counterexamples.
- [Bilateral geometric series for the Poisson kernel](../../harmonic-analysis/fourier-series/summability-kernels/poisson-kernel/has-sum-poisson-kernel-circle.md)
- [Termwise higher derivatives on a real interval](../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/has-sum-iterated-real-deriv-of-power-ser.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4, (6.4.9)–(6.4.10), printed p. 227, and (6.4.12)–(6.4.14), printed pp. 228–229 (not read; unverified), for the disk harmonic expansion and Poisson formula.
- The angular and jet thresholds are derived here.
