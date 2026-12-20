# Goldreich–Peale spin–orbit resonance capture probability theorem

The capture law attributed to Goldreich and Peale, as presented by Murray and Dermott, predicts that the ratio of two tidal torque terms determines the limiting probability of capture as a satellite spins down through a resonance (not read; unverified). The formal target below specifies how to sample the crossing and what counts as capture.

Let the satellite have principal moments $0<A<B<C$ and rotate about its $C$ axis, normal to a Keplerian orbit with eccentricity $0\le e<1$ and mean motion $n>0$. Write $\theta$ for the angle of the long axis from a fixed direction and $\mathcal M$ for the mean anomaly. Near $\dot\theta\approx pn$ with $2p$ a positive integer, the resonant angle is $\gamma=\theta-p\mathcal M$.

With $a$ the semi-major axis, $r$ the orbital radius and $f$ the true anomaly, define

$$
H(p,e)=\frac{1}{2\pi}\int_0^{2\pi}\left(\frac{a}{r}\right)^3\cos(2f-2p\mathcal M)\,d\mathcal M.
$$

In terms of the eccentric anomaly $E$, we use $\mathcal M=E-e\sin E$, $r/a=1-e\cos E$ and

$$
(\cos f,\sin f)=\frac{(\cos E-e,\sqrt{1-e^2}\sin E)}{1-e\cos E}.
$$

Assume $H(p,e)>0$ and put $\omega_0=\sqrt{3(B-A)n^2H(p,e)/C}$. The first part of the formal target is to establish the following expansions as $x\to0^+$:

$$
H(1,x)=1-\tfrac52 x^2+O(x^4),\qquad H(3/2,x)=\tfrac72 x+O(x^3).
$$

Let the averaged tidal torque per unit $C$ be $-a_0-b\dot\gamma$ with $a_0>0$ and $b\ge0$. At a crossing with excess energy $\delta>0$, consider the initial value problem

$$
\ddot\gamma+\frac{\omega_0^2}{2}\sin(2\gamma)=-a_0-b\dot\gamma,\qquad
\gamma(0)=-\frac{\pi}{2},\qquad \dot\gamma(0)=\sqrt{2\delta}.
$$

Call $\delta$ captured if every solution defined for all real times has bounded $\gamma$ for $t\ge0$, without reducing the angle modulo a period. Model the crossing phase by choosing $\delta$ uniformly in $(0,L]$, where $L=\pi a_0+2b\omega_0$. Thus $P(a_0,b)$ is the Lebesgue measure of the captured offsets in this interval divided by $L$.

For $b>0$ and each fixed ratio $q=a_0/(b\omega_0)>0$, the formal target expresses the Goldreich–Peale prediction as the weak-torque limit

$$
\lim_{\varepsilon\to0^+}P(\varepsilon\omega_0^2,\varepsilon\omega_0/q)
=\begin{cases}1,&\pi q\le2,\\ \dfrac{2}{1+\pi q/2},&\pi q>2.\end{cases}
$$

For $b=0$, the target is to show that the captured offsets in $(0,\pi a_0]$ have measure zero for every $a_0>0$.

## Sources

- P. Goldreich and S. J. Peale, Spin-orbit coupling in the solar system, *The Astronomical Journal* 71 (1966), pp. 425-438, [DOI:10.1086/109947](https://doi.org/10.1086/109947), credited for the capture probability, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 5 (Spin-Orbit Coupling), Section 5.5 (Capture into resonance), pp. 189-224, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
