# Clairaut's theorem of geodesy

Heiskanen and Moritz (1967, Sec. 2-8, eq. (2-75), p. 69, and Sec. 2-10, eqs. (2-97) to (2-100), pp. 74-75) and Moritz (1990, Sec. 2.7, eq. (2-151), p. 51) state that, to first order in the flattening, the geometric flattening $f$ and the gravity flattening $\beta$ of a rotating planet whose surface is an equipotential spheroid satisfy $f+\beta=\tfrac{5}{2}m$, where $m$ is the ratio of centrifugal to gravitational acceleration at the equator.

Let a planet of total mass $M\gt0$ rotate rigidly with constant angular velocity $\omega$ about the $z$-axis, with its center of mass at the origin and all its mass inside a closed surface $S$. Outside $S$ the gravitational potential $V$ is harmonic and regular at infinity, and the effective gravity potential is

$$
W(x,y,z) = V(x,y,z) + \frac{1}{2}\omega^2\left(x^2+y^2\right).
$$

Assume that $S$ is a level surface $W=W_0$, symmetric about the rotation axis and the equatorial plane, which in spherical coordinates $(r,\theta)$, with $\theta$ the co-latitude, is the spheroid

$$
r = a\left(1 - f\cos^2\theta\right) + O(f^2),
$$

where $a$ is the equatorial radius, $c$ the polar radius and $f=(a-c)/a$ is a small parameter, and assume that the rotation parameter $m=\omega^2a^3/(GM)$ satisfies $m=O(f)$. Let $g=|\nabla{W}|$ on $S$, let $g_e$ and $g_p$ be its equatorial and polar values, and let $\beta=(g_p-g_e)/g_e$. Heiskanen and Moritz (1967, Secs. 2-8 and 2-10) state that then, up to terms of order $f^2$, the external potential is

$$
V(r,\theta) = \frac{GM}{r}\left[1 - J_2\left(\frac{a}{r}\right)^2P_2(\cos\theta)\right] + O(f^2), \qquad P_2(t) = \frac{3t^2-1}{2},
$$

with

$$
J_2 = \frac{2f-m}{3} + O(f^2),
$$

gravity on $S$ at latitude $\varphi$ (geocentric or geodetic, which differ by $O(f)$) is

$$
g(\varphi) = g_e\left(1 + \beta\sin^2\varphi\right) + O(f^2),
$$

and

$$
f + \beta = \frac{5}{2}m + O(f^2).
$$

## Expansion

Following Heiskanen and Moritz (1967, Secs. 2-7 to 2-10), break this node into planned pages for:

- the expansion of a function harmonic outside a sphere and regular at infinity in exterior solid spherical harmonics, with the Legendre polynomial $P_2$ (statement prerequisite);
- the normal potential of an equipotential ellipsoid of revolution, the exterior solution that Stokes's theorem makes unique (proof prerequisite);
- the first-order expansion of that normal potential and its gradient in $f$ and $m$, giving $J_2$, $g(\varphi)$ and $f+\beta$ (proof prerequisite).

## Depends on

None.

## Proof depends on

- [Stokes's theorem of physical geodesy and Stokes's integral formula](../physical-geodesy-and-inverse-gravimetry/stokes-theorem-and-geoid-integral-formula.md)

## Sources

- A. C. Clairaut, *Théorie de la figure de la terre, tirée des principes de l'hydrostatique*, Durand, Paris, 1743, credited through W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 2-8, eq. (2-75), p. 69, and Sec. 2-10, eqs. (2-97) to (2-100), pp. 74-75 (not read; unverified).
- H. Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann, Karlsruhe, 1990, Sec. 2.7, eq. (2-151), p. 51 (not read; unverified).
