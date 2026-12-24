# Boundary squeezing and double-exponential decay

Fix the initial data, parameters $\delta,\epsilon$, and moving bounds $a,b$ of the [trapping result](kiselev-sverak-trapped-vorticity-region.md). Let $\Omega$ be the nonlocal integral in the [sector velocity asymptotics at the lowest boundary point](kiselev-sverak-near-boundary-velocity-key-lemma.md). There is a constant $C>0$, depending only on $\gamma$ (not on $\epsilon$, the initial data or time), such that, on intervals where $0<a(t)<b(t)<1$,

$$
\frac{d}{dt}\log b(t)\ge-\Omega(b(t),b(t),t)-C,
$$

$$
\frac{d}{dt}\log a(t)
\le\frac{1}{2\pi}\bigl(\log a(t)-\log b(t)\bigr)
-\Omega(b(t),b(t),t)+C.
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
- [Kiselev–Šverák region below the diagonal](kiselev-sverak-region-below-the-diagonal.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Sector velocity asymptotics at the lowest boundary point of odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)

## Proof depends on

- [Sector velocity asymptotics at the lowest boundary point of odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

- Prove that on any interval where $0 < a(t) < b(t) < 1$, the moving bounds satisfy $\frac{d}{dt}(\log a(t) - \log b(t)) \le \frac{1}{2\pi}(\log a(t) - \log b(t)) + 2C$ (Kiselev and Šverák, 2014, Section 4, proof of Theorem 1.1, (4.13), p. 1217).
- Prove that $t\mapsto e^{-t/(2\pi)}\bigl(\log a(t)-\log b(t)+4\pi C\bigr)$ is nonincreasing on any interval where $0<a(t)<b(t)<1$: by the previous step its derivative is at most $0$, so the [mean value theorem](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) gives the monotonicity.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 4, Proof of Theorem 1.1, lower and upper envelope estimates, logarithmic differential inequalities, and the final Gronwall estimate, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); step locators are its printed pages.
