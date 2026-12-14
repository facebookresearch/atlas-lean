# Boundary squeezing and double-exponential decay

**Lemma.** Fix the initial data, parameters $\delta,\epsilon$, and moving bounds $a,b$ of the [trapping result](kiselev-sverak-trapped-vorticity-region.md). Thus $a(0)=\epsilon^{10}$, $b(0)=\epsilon$, and $0<\epsilon<\delta$ is sufficiently small. Let $\Omega$ be the nonlocal integral in the [near-boundary velocity asymptotics](kiselev-sverak-near-boundary-velocity-key-lemma.md). There is a constant $C>0$, independent of time, such that, on intervals where $0<a(t)<b(t)<1$,

$$
\frac{d}{dt}\log b(t)\ge-\Omega(b(t),b(t),t)-C,
$$

$$
\frac{d}{dt}\log a(t)
\le\frac{1}{2\pi}\bigl(\log a(t)-\log b(t)\bigr)
-\Omega(b(t),b(t),t)+C,
$$

and hence

$$
\frac{d}{dt}\bigl(\log a(t)-\log b(t)\bigr)
\le\frac{1}{2\pi}\bigl(\log a(t)-\log b(t)\bigr)+2C.
$$

For a sufficiently large universal constant $C>0$,

$$
\log a(t)-\log b(t)
\le (9\log\epsilon+C)\exp(t/(2\pi)).
$$

After choosing $\epsilon$ sufficiently small so that $-\log\epsilon>C$, the moving bounds remain ordered and positive for every finite $t\ge 0$, are decreasing, and satisfy

$$
\log a(t)\le 8\exp(t/(2\pi))\log\epsilon,\qquad
a(t)\le\epsilon^{8\exp(t/(2\pi))}.
$$

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Near-boundary velocity asymptotics for odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Kiselev–Šverák region below the diagonal](kiselev-sverak-region-below-the-diagonal.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Near-boundary velocity asymptotics for odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- Kiselev–Šverák, Section 4, bounded strip-integral comparisons, polar integration over $\mathcal O_t$, logarithmic differential inequalities, and Gronwall's lemma.

## Expansion

Put the integral comparison for the lower envelope at $b$, its counterpart for the upper envelope at $a$, and the polar integral over the trapped region on separate result pages. Expand the Gronwall step with the constants used in the integrated estimate. Establish global continuation, positivity at finite times, and strict ordering of the moving bounds.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 4, Proof of Theorem 1.1, lower and upper envelope estimates, logarithmic differential inequalities, and the final Gronwall estimate, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
