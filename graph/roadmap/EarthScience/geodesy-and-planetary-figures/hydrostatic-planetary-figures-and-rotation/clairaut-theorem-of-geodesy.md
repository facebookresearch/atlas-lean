# Clairaut's theorem of geodesy

To first order in the flattening, the geometric flattening $f$ and the gravity flattening $\beta$ of a rotating planet whose surface is an equipotential spheroid satisfy $f+\beta=\tfrac{5}{2}m$, where $m$ is the ratio of centrifugal to gravitational acceleration at the equator.

Let a planet of total mass $M\gt0$ rotate rigidly with constant angular velocity $\omega$ about the $z$-axis, with its center of mass at the origin and all its mass inside a closed surface $S$. Outside $S$ the gravitational potential $V$ is harmonic and regular at infinity, and the effective gravity potential is

$$
W(x,y,z) = V(x,y,z) + \frac{1}{2}\omega^2\left(x^2+y^2\right).
$$

Assume that $S$ is a level surface $W=W_0$, symmetric about the rotation axis and the equatorial plane, which in spherical coordinates $(r,\theta)$, with $\theta$ the co-latitude, is the spheroid

$$
r = a\left(1 - f\cos^2\theta\right) + O(f^2),
$$

where $a$ is the equatorial radius, $c$ the polar radius and $f=(a-c)/a$ is a small parameter, and assume that the rotation parameter $m=\omega^2a^3/(GM)$ satisfies $m=O(f)$. Let $g=|\nabla{W}|$ on $S$, let $g_e$ and $g_p$ be its equatorial and polar values, and let $\beta=(g_p-g_e)/g_e$. Then, up to terms of order $f^2$, the external potential is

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

The hypotheses involve only the surface $S$, the mass $M$ and the angular velocity $\omega$; no assumption on the internal density distribution is needed.

## Depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)
- [J2 acceleration](../../../Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/j2-accel.md)

## Proof depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)
- [J2 acceleration](../../../Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/j2-accel.md)

## Sources

- A. C. Clairaut, *Théorie de la figure de la terre, tirée des principes de l'hydrostatique*, Durand, Paris, 1743.
- W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, pp. 491-492, [DOI:10.1007/bf02525647](https://doi.org/10.1007/bf02525647).
- B. Hofmann-Wellenhof and H. Moritz, *Physical Geodesy*, 2nd edition, Springer, Vienna, 2006.
- H. Jeffreys, *The Earth: Its Origin, History and Physical Constitution*, 6th edition, Cambridge University Press, 1976.
