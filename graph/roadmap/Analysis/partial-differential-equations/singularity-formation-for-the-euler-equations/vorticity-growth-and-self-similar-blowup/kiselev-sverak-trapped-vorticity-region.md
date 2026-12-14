# Vorticity trapping between moving vertical boundaries

**Lemma.** Fix smooth initial data $\omega_0\in C^\infty(D)$ in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md) that is odd in $x_1$ and satisfies $0\le\omega_0\le 1$ on $D^+$, $\|\omega_0\|_{L^\infty(D^\circ)}=1$, and $\omega_0=1$ on $D^+\cap\{x_1\ge\delta\}$ for a strip width $\delta>0$. Fix a sufficiently small $\gamma>0$ and choose $\delta>0$ sufficiently small for the [near-boundary velocity asymptotics](kiselev-sverak-near-boundary-velocity-key-lemma.md) and

$$
C_1\log\delta^{-1}>100C(\gamma),
$$

where $C_1$ is from the logarithmic integral bound and $C(\gamma)$ bounds the error terms $B_1,B_2$ of the near-boundary velocity asymptotics.

For $0<s<1$, define the horizontal velocity envelopes

$$
\underline u_1(s,t)=
\min_{\substack{(s,x_2)\in D^+\\x_2<s}}u_1(s,x_2,t),
\qquad
\overline u_1(s,t)=
\max_{\substack{(s,x_2)\in D^+\\x_2<s}}u_1(s,x_2,t).
$$

For sufficiently small $0<\epsilon<\delta$, let $a,b$ be the moving bounds specified by

$$
\dot a(t)=\overline u_1(a(t),t),\quad a(0)=\epsilon^{10},
\qquad
\dot b(t)=\underline u_1(b(t),t),\quad b(0)=\epsilon.
$$

Assume in addition that $\omega_0=1$ on $\mathcal O(\epsilon^{10},\epsilon)$. On every time interval on which these envelopes and moving bounds are defined and $0<a(t)<b(t)<1$, the vorticity satisfies

$$
\omega(x,t)=1\qquad(x\in\mathcal O_t),
\qquad
\mathcal O_t=\mathcal O(a(t),b(t)).
$$

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Near-boundary velocity asymptotics for odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Kiselev–Šverák region below the diagonal](kiselev-sverak-region-below-the-diagonal.md)
- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Near-boundary velocity asymptotics for odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- Kiselev–Šverák, Section 4, diagonal velocity comparison and exclusion of incoming trajectories through the diagonal, moving vertical segments, and disk boundary.

## Expansion

Justify attainment of the minimum and maximum on the strict slices $x_2<s$, their local Lipschitz regularity in $s$, and existence of the stated moving bounds. Put the diagonal trajectory-direction estimate and the moving-boundary no-entry argument on result pages. Establish tangency of boundary trajectories and vorticity transport for the chosen solution. Construct smooth initial data satisfying both the strip and plateau conditions, including the sharp cutoff.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 4, Proof of Theorem 1.1, velocity envelopes, moving-boundary equations, diagonal comparison, and the assertion that vorticity equals one on the moving region, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
