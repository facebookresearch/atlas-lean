# Brouwer–Kozai J2 nodal regression and critical-inclination theorem

For $J_2\ne0$, the first-order secular drift of a satellite's argument of pericenter vanishes at exactly two inclinations, one prograde and one retrograde.

Let a satellite move in the axisymmetric potential

$$
U(r,\phi)=-\frac{GM}{r}\left[1-J_2\left(\frac{R}{r}\right)^2P_2(\sin\phi)\right],\qquad P_2(x)=\frac{3x^2-1}{2},
$$

where $r$ is the distance from the planet's center, $\phi$ the latitude, $GM>0$ the gravitational parameter, $R>0$ the equatorial radius and $J_2$ a real oblateness coefficient. Take osculating elements relative to the equator: semi-major axis $a>0$, eccentricity $0<e<1$, inclination $0<i<\pi$, longitude of the ascending node $\Omega$, argument of pericenter $\omega$ and mean anomaly $\mathcal{M}$. Set $n=\sqrt{GM/a^3}$ and $p=a(1-e^2)$.

Let $\overline{\mathcal R}(a,e,i,\omega)$ be the average of the disturbing function $\mathcal R=-U-GM/r$ over one orbit, taken uniformly in mean anomaly, with $\sin\phi=\sin i\sin(\omega+f)$ at true anomaly $f$. For every $\omega\in\mathbb R$ we have $\partial_\omega\overline{\mathcal R}=0$. To first order in $J_2$, Lagrange's planetary equations applied to this average give the secular rates

$$
\dot\Omega=-\frac{3}{2}nJ_2\left(\frac{R}{p}\right)^2\cos i,\qquad\dot\omega=\frac{3}{4}nJ_2\left(\frac{R}{p}\right)^2(5\cos^2i-1),
$$

$$
\dot{\mathcal{M}}=n+\frac{3}{4}nJ_2\left(\frac{R}{p}\right)^2\sqrt{1-e^2}\,(3\cos^2i-1).
$$

For $J_2>0$ the node regresses for prograde orbits ($\cos i>0$) and advances for retrograde orbits ($\cos i<0$). For $J_2\ne0$ the argument of pericenter is secularly stationary if and only if $\cos^2i=1/5$, that is

$$
i=i_c=\arccos\frac{1}{\sqrt{5}}\qquad\text{or}\qquad i=\pi-i_c.
$$

## Sources

- D. Brouwer, Solution of the problem of artificial satellite theory without drag, *The Astronomical Journal* 64 (1959), pp. 378-397, [DOI:10.1086/107958](https://doi.org/10.1086/107958), credited for the secular rates and the critical inclination, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 6 (The Disturbing Function), Section 6.11 (The effect of planetary oblateness), pp. 225-273, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
- Y. Kozai, The motion of a close earth satellite, *The Astronomical Journal* 64 (1959), pp. 367-377, [DOI:10.1086/107957](https://doi.org/10.1086/107957), credited for the first-order secular rates, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 6 (The Disturbing Function), Section 6.11 (The effect of planetary oblateness), pp. 225-273, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
