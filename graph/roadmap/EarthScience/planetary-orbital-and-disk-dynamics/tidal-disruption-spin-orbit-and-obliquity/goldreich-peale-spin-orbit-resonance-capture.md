# Goldreich–Peale spin–orbit resonance capture probability theorem

A tidally despinning satellite crossing a spin–orbit resonance is captured with a probability fixed by the ratio of the constant and velocity-dependent parts of the tidal torque.

Let a satellite with principal moments $A<B<C$ spin about its $C$ axis, normal to its Keplerian orbit of semi-major axis $a$, eccentricity $e$ and mean motion $n$, and let $\theta$ be the angle of its long axis from a fixed direction, $f$ the true anomaly and $\mathcal{M}$ the mean anomaly. Near the resonance $\dot\theta\approx pn$ with $2p$ a positive integer, set $\gamma=\theta-p\mathcal{M}$, and define

$$
H(p,e)=\frac{1}{2\pi}\int_0^{2\pi}\left(\frac{a}{r}\right)^3\cos(2f-2p\mathcal{M})\,d\mathcal{M},\qquad\omega_0^2=3\frac{B-A}{C}n^2H(p,e),
$$

so that $H(1,e)=1-\frac{5}{2}e^2+O(e^4)$ and $H(3/2,e)=\frac{7}{2}e+O(e^3)$. Assume $H(p,e)>0$ and that the orbit-averaged tidal torque per unit $C$ near the resonance is $-a_0-b\dot\gamma$ with constants $a_0>0$ and $b\ge0$, so that the averaged equation is

$$
\ddot\gamma+\frac{\omega_0^2}{2}\sin2\gamma=-a_0-b\dot\gamma.
$$

Consider trajectories approaching the resonance from $\dot\gamma>0$, with the phase at which they reach the separatrix uniformly distributed. In the limit $a_0/\omega_0^2\to0$ and $b/\omega_0\to0$ with $a_0/(b\omega_0)$ fixed, the probability of capture into libration about the resonance is

$$
P=\begin{cases}1,&\pi a_0\le2b\omega_0,\\ \dfrac{2}{1+\pi a_0/(2b\omega_0)},&\pi a_0>2b\omega_0.\end{cases}
$$

In particular a torque independent of $\dot\gamma$ ($b=0$) gives zero capture probability.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Sources

- P. Goldreich and S. J. Peale, Spin-orbit coupling in the solar system, *The Astronomical Journal* 71 (1966), pp. 425-438, [DOI:10.1086/109947](https://doi.org/10.1086/109947), credited for the capture probability, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 5 (Spin-Orbit Coupling), Section 5.5 (Capture into resonance), pp. 189-224, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
