# Normalized double-exponential vorticity gradient lower bound

**Theorem.** In the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md), for sufficiently small parameters $0<\epsilon<\delta<1$, there exist smooth initial vorticity $\omega_0\in C^\infty(D)$ — odd in $x_1$, with $0\le\omega_0\le 1$ on $D^+$, $\omega_0=1$ on $D^+\cap\{x_1\ge\delta\}$ and on $\mathcal O(\epsilon^{10},\epsilon)$, $\|\omega_0\|_{L^\infty(D^\circ)}=1$, $\|\nabla\omega_0\|_{L^\infty(D^\circ)}>1$, and $\|\nabla\omega_0\|_{L^\infty(D^\circ)}\lesssim\epsilon^{-10}$ — and a constant $c>0$ such that the corresponding global smooth Euler solution $\omega(x,t)$ satisfies, for every $t\ge 0$,

$$
\|\nabla\omega(\cdot,t)\|_{L^\infty(D^\circ)}
\ge
\left(\|\nabla\omega_0\|_{L^\infty(D^\circ)}\right)^{c\exp(ct)}.
$$

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Boundary squeezing and double-exponential decay](kiselev-sverak-boundary-squeezing-inequality.md)
- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Boundary squeezing and double-exponential decay](kiselev-sverak-boundary-squeezing-inequality.md)
- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- Kiselev–Šverák, Section 4, comparison with the boundary characteristic starting at horizontal coordinate $\epsilon^{10}$ and the initial gradient estimate $\|\nabla\omega_0\|_{L^\infty}\lesssim\epsilon^{-10}$.

## Expansion

Put the boundary-characteristic comparison with $a(t)$, transport of its initial vorticity value, and the conversion of its distance from the vertical axis into a gradient lower bound on result pages. Make the smooth cutoff construction and the constant in the initial gradient estimate precise. Complete the quantitative comparison giving the normalized bound for every $t\ge 0$, and establish the global smooth-solution and vorticity-transport steps.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Theorem 1.1; Section 4, Proof of Theorem 1.1, paragraph following the final Gronwall estimate, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
