# Taylor's Kelvin-wave reflection and amphidromic-point theorem

Taylor (1922) states that in a closed-ended rotating channel below the Poincaré cutoff frequency, a Kelvin wave reflected with evanescent Poincaré modes has unit reflection modulus and produces amphidromic points that, far from the closed end, approach points on the channel axis spaced half a Kelvin wavelength apart.

Consider the linear rotating shallow-water equations on an $f$-plane with $f > 0$, constant depth $H > 0$, and $c = \sqrt{gH}$, in the semi-infinite channel $\{x > 0,\ 0 < y < b\}$ with no normal flow at $y = 0$, $y = b$, and $x = 0$. Seek time-harmonic solutions $\eta(x, y) e^{-i\sigma t}$ with $\sigma > 0$, $\sigma \neq f$, satisfying

$$
\sigma^2 < f^2 + \frac{\pi^2 c^2}{b^2},
$$

so that every Poincaré channel mode is evanescent. For $n \ge 1$, set $\kappa_n = \left(n^2\pi^2/b^2 - (\sigma^2 - f^2)/c^2\right)^{1/2} > 0$ and

$$
\eta_n(x, y) = e^{-\kappa_n x}\left(\cos\frac{n\pi y}{b} - i\,\frac{f\kappa_n b}{\sigma n\pi}\sin\frac{n\pi y}{b}\right),
$$

which satisfy the side-wall conditions $v = 0$ at $y \in \{0, b\}$. With $k = \sigma/c$, consider Taylor's modal expansion for an incident Kelvin wave of amplitude $A \neq 0$ trapped against $y = b$ and travelling toward the closed end:

$$
\eta(x, y) = A\,e^{-f(b - y)/c} e^{-ikx} + R A\,e^{-fy/c} e^{ikx} + \sum_{n \ge 1} a_n \eta_n(x, y),
$$

where the reflected Kelvin wave is trapped against $y = 0$; call $R \in \mathbb{C}$ and a square-summable sequence $(a_n)_{n \ge 1} \in \ell^2$ admissible if this $\eta$, with the corresponding velocities, solves the equations and satisfies the head boundary condition $u(x, y) \to 0$ for every $y \in (0, b)$ and $\int_0^b |u(x, y)|^2\,dy \to 0$ as $x \to 0^+$. The second part excludes a source in a corner of the closed end; the first part alone would allow one, and then even $R = 0$ can occur. Taylor (1922, Sections 2–5, pp. 151–168), Hendershott and Speranza (1971, Section 2, pp. 960–965), Gill (1982, Section 10.5) and Pedlosky (2003, Section 3.9) state that admissible $R$ and $(a_n)$ exist, and that for all admissible $R$ and $(a_n)$:

1. $|R| = 1$, because the evanescent Poincaré modes carry no time-averaged energy flux away from $x = 0$;
2. away from the closed end, $\eta$ equals the two-Kelvin superposition up to an error $O(e^{-\kappa_1 x})$ uniformly in $y \in [0, b]$;
3. the two-Kelvin superposition vanishes in $x > 0$, $y \in [0, b]$ precisely at the points

    $$
    y = \frac{b}{2}, \qquad x = x_0 + \frac{m\pi c}{\sigma} > 0, \quad m \in \mathbb{Z},
    $$

    where $x_0 = (\pi - \arg R)\,c / (2\sigma)$, and each zero is nondegenerate. Consequently, for all sufficiently large $m$, the full field $\eta$ has nondegenerate amphidromic points (zeros of tidal amplitude around which the phase winds once) at distances converging exponentially as $O(e^{-\kappa_1 x})$ to these positions along the channel axis. The positions are spaced exactly half a Kelvin wavelength $\pi c/\sigma$ apart, the amphidromic points of the full field asymptotically so.

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Coastal Kelvin wave dispersion and unidirectional trapping](coastal-kelvin-wave-dispersion.md)
- [Poincare (inertia-gravity) wave dispersion on an f-plane](poincare-inertia-gravity-wave-dispersion.md)

## Proof depends on

- [Coastal Kelvin wave dispersion and unidirectional trapping](coastal-kelvin-wave-dispersion.md)
- [Poincare (inertia-gravity) wave dispersion on an f-plane](poincare-inertia-gravity-wave-dispersion.md)

## Sources

- G. I. Taylor, *Tidal oscillations in gulfs and rectangular basins*, Proc. Lond. Math. Soc. s2-20(1) (1922), 148–181, [DOI:10.1112/plms/s2-20.1.148](https://doi.org/10.1112/plms/s2-20.1.148), Sections 2–5, pp. 151–168 (not read; unverified).
- M. C. Hendershott and A. Speranza, *Co-oscillating tides in long, narrow bays; the Taylor problem revisited*, Deep-Sea Res. 18(10) (1971), 959–980, [DOI:10.1016/0011-7471(71)90002-7](https://doi.org/10.1016/0011-7471(71)90002-7), Section 2, pp. 960–965 (not read; unverified).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30), Section 10.5 (not read; unverified).
- J. Pedlosky, *Waves in the Ocean and Atmosphere*, Springer (2003), [DOI:10.1007/978-3-662-05131-3](https://doi.org/10.1007/978-3-662-05131-3), Section 3.9 (not read; unverified).
