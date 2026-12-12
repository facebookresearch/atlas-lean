# Kramers Underdamped Energy-Diffusion Escape Rate

At weak friction, thermally activated escape of a Langevin particle from a metastable well is limited by slow diffusion in energy, and the rate is proportional to the friction: $k\simeq\gamma\,\frac{I(E_b)}{k_BT}\,\frac{\omega_a}{2\pi}\,e^{-E_b/k_BT}$, where $I(E_b)$ is the action of the barrier-energy orbit.

Consider a particle of unit mass on $\mathbb{R}$ with potential $U\in C^3(\mathbb{R})$ obeying the Langevin (Klein–Kramers) dynamics

$$
dx_t=v_t\,dt,\qquad dv_t=-U'(x_t)\,dt-\gamma v_t\,dt+\sqrt{2\gamma k_BT}\,dW_t,
$$

where $\gamma>0$ is the friction rate, $T>0$ the temperature, $\beta=1/(k_BT)$, and $W$ a standard Brownian motion. Assume the following shape conditions:

- $U$ has a nondegenerate local minimum at $x_a$ with $U(x_a)=0$ and $U''(x_a)=\omega_a^2>0$;
- $U$ has a nondegenerate local maximum at $x_b>x_a$ with $U(x_b)=E_b>0$ and $U''(x_b)=-\omega_b^2 < 0$, and $U'>0$ on $(x_a,x_b)$;
- there is $x_L < x_a$ with $U(x_L)=E_b$ and $U' < 0$ on $(-\infty,x_a)$, and $U(x)\to+\infty$ as $x\to-\infty$;
- there is $x_c>x_b$ with $U' < 0$ on $(x_b,x_c]$.

For $0 < E\le E_b$ let $x_-(E) < x_+(E)$ be the turning points in $[x_L,x_b]$ with $U(x_\pm(E))=E$, and let

$$
I(E)=2\int_{x_-(E)}^{x_+(E)}\sqrt{2\,(E-U(x))}\,dx
$$

be the action of the closed orbit of $H=v^2/2+U(x)$ at energy $E$ in the well; at $E=E_b$ it is the action of the separatrix loop, which is finite. Let $\tau$ be the first time with $x_t\ge x_c$ for the process started at $(x_a,0)$, and define the escape rate $k(\gamma,T)=1/\mathbb{E}[\tau]$.

Theorem. For each fixed $T>0$ the limit $K(T)=\lim_{\gamma\downarrow 0}k(\gamma,T)/\gamma$ exists and is positive, and

$$
K(T)=\frac{I(E_b)}{k_BT}\,\frac{\omega_a}{2\pi}\,e^{-E_b/(k_BT)}\,\bigl(1+o(1)\bigr)\qquad\text{as } T\downarrow 0 .
$$

Equivalently, in the regime $\Delta=\gamma I(E_b)/(k_BT)\ll 1$ with $E_b\gg k_BT$, the leading-order rate is $k\simeq\gamma\,\frac{I(E_b)}{k_BT}\,\frac{\omega_a}{2\pi}\,e^{-E_b/(k_BT)}$, linear in the friction.

## Context

Kramers identified the weak-damping regime, in which energy exchange with the bath rather than passage over the barrier is the bottleneck, so that transition-state theory overestimates the rate by the large factor $1/\Delta$. Together with the moderate-friction result it brackets the Kramers turnover.

## Depends on

None.

## Proof depends on

None.

## Expansion

As $\gamma\downarrow 0$ the energy $H(x_t,v_t)$ varies on the slow time scale $1/\gamma$ while the phase rotates along the unperturbed orbit, and stochastic averaging reduces the dynamics below $E_b$ to a one-dimensional diffusion in energy, with drift and diffusion coefficients proportional to $\gamma$ and expressed through $I(E)$ and the period $I'(E)$, absorbed at $E=E_b$. The mean first-passage time of this diffusion is an explicit double integral, and Laplace's method at $E=E_b$ (outer integral) and at $E=0$ (inner integral, where $I(E)\approx 2\pi E/\omega_a$) yields the stated constant. Prerequisites are action–angle variables for one-degree-of-freedom wells including the logarithmic period singularity at the separatrix, a stochastic averaging principle for weakly dissipative Hamiltonian systems with exit at the separatrix, the explicit mean first-passage formula for one-dimensional diffusions, and Laplace asymptotics of the resulting double integral.

## Sources

- H. A. Kramers, Brownian motion in a field of force and the diffusion model of chemical reactions, Physica 7 (1940) 284–304. [doi:10.1016/s0031-8914(40)90098-2](https://doi.org/10.1016/s0031-8914%2840%2990098-2)
- P. Hänggi, P. Talkner and M. Borkovec, Reaction-rate theory: fifty years after Kramers, Rev. Mod. Phys. 62 (1990) 251–341, Sec. V. [doi:10.1103/revmodphys.62.251](https://doi.org/10.1103/revmodphys.62.251)
