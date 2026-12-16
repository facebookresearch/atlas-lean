# Brouwer–Kozai J2 nodal regression and critical-inclination theorem

The oblateness of a planet makes a satellite orbit's node regress and its pericenter precess at rates fixed by the inclination, and the pericenter is stationary exactly at the critical inclination $\arccos(1/\sqrt{5})$.

Let a satellite move in the axisymmetric potential

$$
U(r,\phi)=-\frac{GM}{r}\left[1-J_2\left(\frac{R}{r}\right)^2P_2(\sin\phi)\right],\qquad P_2(x)=\frac{3x^2-1}{2},
$$

where $\phi$ is latitude, $R$ the equatorial radius and $J_2$ the oblateness coefficient. Let $a,e,i,\Omega,\omega,\mathcal{M}$ be the osculating elements relative to the equator, $n=\sqrt{GM/a^3}$ and $p=a(1-e^2)$. To first order in $J_2$, the orbit-averaged secular rates are

$$
\dot{a}=\dot{e}=\dot{i}=0,\qquad\dot\Omega=-\frac{3}{2}nJ_2\left(\frac{R}{p}\right)^2\cos i,\qquad\dot\omega=\frac{3}{4}nJ_2\left(\frac{R}{p}\right)^2(5\cos^2i-1),
$$

$$
\dot{\mathcal{M}}=n+\frac{3}{4}nJ_2\left(\frac{R}{p}\right)^2\sqrt{1-e^2}\,(3\cos^2i-1).
$$

Consequently, for $J_2>0$ the node regresses for prograde orbits and advances for retrograde orbits, and the pericenter is secularly stationary if and only if $\cos^2i=1/5$, that is

$$
i=i_c=\arccos\frac{1}{\sqrt{5}}\approx63.43^\circ\qquad\text{or}\qquad i=180^\circ-i_c\approx116.57^\circ.
$$

At these inclinations the factor $1-5\cos^2i$ appears as a small divisor in the second-order theory, which is therefore singular there.

## Depends on

- [J2 acceleration](../../../Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/j2-accel.md)
- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

- [J2 acceleration](../../../Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/j2-accel.md)

## Sources

- D. Brouwer, Solution of the problem of artificial satellite theory without drag, *The Astronomical Journal* 64 (1959), pp. 378-397, [DOI:10.1086/107958](https://doi.org/10.1086/107958), credited for the secular rates and the critical inclination, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 6 (The Disturbing Function), Section 6.11 (The effect of planetary oblateness), pp. 225-273, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
- Y. Kozai, The motion of a close earth satellite, *The Astronomical Journal* 64 (1959), pp. 367-377, [DOI:10.1086/107957](https://doi.org/10.1086/107957), credited for the first-order secular rates, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 6 (The Disturbing Function), Section 6.11 (The effect of planetary oblateness), pp. 225-273, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
