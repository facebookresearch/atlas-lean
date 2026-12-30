# Normalized double-exponential vorticity gradient lower bound

In the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md), for sufficiently small parameters $0<\epsilon<\delta<1$, there exist smooth initial vorticity $\omega_0\in C^\infty(D)$ — odd in $x_1$, with $0\le\omega_0\le 1$ on $D^+$, $\omega_0=1$ on $D^+\cap\{x_1\ge\delta\}$ and on the [region below the diagonal](kiselev-sverak-region-below-the-diagonal.md) $\mathcal O(\epsilon^{10},\epsilon)$, $\|\omega_0\|_{L^\infty(D^\circ)}=1$, $\|\nabla\omega_0\|_{L^\infty(D^\circ)}>1$, and $\|\nabla\omega_0\|_{L^\infty(D^\circ)}\lesssim\epsilon^{-10}$ — and a constant $c>0$ such that the corresponding global smooth Euler solution $\omega(x,t)$ satisfies, for every $t\ge 0$,

$$
\|\nabla\omega(\cdot,t)\|_{L^\infty(D^\circ)}
\ge
\left(\|\nabla\omega_0\|_{L^\infty(D^\circ)}\right)^{c\exp(ct)}.
$$

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Kiselev–Šverák region below the diagonal](kiselev-sverak-region-below-the-diagonal.md)

## Proof depends on

- [Global smooth Euler flow on the disk](global-smooth-euler-flow-on-the-disk.md), for the solution with the chosen initial data and its odd symmetry in $x_1$.
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Boundary squeezing and double-exponential decay](kiselev-sverak-boundary-squeezing-inequality.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the horizontal slice between the symmetry axis and a point of $\mathcal O_t$.

## Expansion

The construction needs a global smooth solution on the disk that preserves odd symmetry,
with trapping and boundary squeezing for that same solution on every finite time interval.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Theorem 1.1; Section 4, Proof of Theorem 1.1, paragraph following the final Gronwall estimate, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); step locators are its printed pages.
