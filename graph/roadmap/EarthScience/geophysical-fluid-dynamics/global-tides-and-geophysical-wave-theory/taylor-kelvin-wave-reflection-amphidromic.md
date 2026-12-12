# Taylor's Kelvin-wave reflection and amphidromic-point theorem

A Kelvin wave entering a closed-ended rotating channel is reflected into an equal-amplitude Kelvin wave on the opposite wall with the help of evanescent Poincaré modes, and the resulting tide has amphidromic points along the channel axis spaced half a Kelvin wavelength apart.

## Statement

Consider the linear rotating shallow-water equations on an $f$-plane with $f>0$, constant depth $H$ and $c=\sqrt{gH}$, in the semi-infinite channel $\{x>0,\ 0<y<b\}$ with no normal flow at $y=0$, $y=b$ and $x=0$. Seek time-harmonic solutions $\eta(x,y)e^{-i\sigma t}$ with $\sigma>0$ satisfying

$$
\sigma^2<f^2+\frac{\pi^2c^2}{b^2},
$$

so that every Poincaré channel mode is evanescent. For $n\ge 1$ set $\kappa_n=\left(n^2\pi^2/b^2-(\sigma^2-f^2)/c^2\right)^{1/2}>0$ and

$$
\eta_n(x,y)=e^{-\kappa_n x}\left(\cos\frac{n\pi y}{b}-i\,\frac{f\kappa_n b}{\sigma n\pi}\sin\frac{n\pi y}{b}\right),
$$

which satisfy the side-wall conditions. With $k=\sigma/c$, Taylor's solution for an incident Kelvin wave of amplitude $A\neq 0$ trapped against $y=b$ and travelling toward the closed end is

$$
\eta=A\,e^{-f(b-y)/c}e^{-ikx}+R A\,e^{-fy/c}e^{ikx}+\sum_{n\ge 1}a_n\eta_n ,
$$

where the reflected Kelvin wave is trapped against $y=0$ and the coefficients $R,a_n$ are fixed by the condition $u=0$ at $x=0$. The theorem asserts: (i) such $R$ and square-summable $(a_n)$ exist; (ii) $|R|=1$, because the evanescent modes carry no energy flux; (iii) away from the head the field equals the superposition of the two Kelvin waves up to an error $O(e^{-\kappa_1x})$; (iv) the two-Kelvin superposition vanishes exactly at the points

$$
y=\frac b2,\qquad x=x_0+\frac{m\pi c}{\sigma}>0,\quad m\in\mathbb{Z},
$$

where $x_0$ is determined by $\arg R$, and each zero is nondegenerate. Hence the full tide has amphidromic points (zeros of tidal amplitude around which the phase rotates once) at distances converging exponentially to these positions: on the channel axis, spaced half a Kelvin wavelength $\pi c/\sigma$ apart.

## Depends on

- [f-plane and beta-plane shallow water equations](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)
- [Coastal Kelvin wave dispersion](../rotating-shallow-water-waves/coastal-kelvin-wave-dispersion.md)
- [Poincaré inertia–gravity wave dispersion](../rotating-shallow-water-waves/poincare-inertia-gravity-wave-dispersion.md)

## Proof depends on

- [Coastal Kelvin wave dispersion](../rotating-shallow-water-waves/coastal-kelvin-wave-dispersion.md)
- [Poincaré inertia–gravity wave dispersion](../rotating-shallow-water-waves/poincare-inertia-gravity-wave-dispersion.md)

## Sources

- G. I. Taylor, Tidal oscillations in gulfs and rectangular basins, Proceedings of the London Mathematical Society (2) 20 (1922).
- W. Thomson (Lord Kelvin), On gravitational oscillations of rotating water, Proceedings of the Royal Society of Edinburgh 10 (1879).
- A. E. Gill, Atmosphere–Ocean Dynamics, Academic Press, 1982.
- J. Pedlosky, Waves in the Ocean and Atmosphere, Springer, 2003.
