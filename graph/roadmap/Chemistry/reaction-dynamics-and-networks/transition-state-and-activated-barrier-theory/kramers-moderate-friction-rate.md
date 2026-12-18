# Kramers Moderate-to-Strong Friction Transmission Coefficient

For Langevin dynamics with friction strong enough to keep the well thermalized, the escape rate is the transition-state rate $\frac{\omega_a}{2\pi}e^{-E_b/k_BT}$ times the Kramers factor $\kappa=\sqrt{1+(\gamma/2\omega_b)^2}-\gamma/2\omega_b\in(0,1)$, which tends to 1 at weak friction and decays like $\omega_b/\gamma$ at strong friction.

Consider a particle of unit mass on $\mathbb{R}$ with potential $U\in C^3(\mathbb{R})$ obeying the Langevin dynamics

$$
dx_t=v_t\,dt,\qquad dv_t=-U'(x_t)\,dt-\gamma v_t\,dt+\sqrt{2\gamma k_BT}\,dW_t,
$$

with fixed friction rate $\gamma>0$, temperature $T>0$, $\beta=1/(k_BT)$, and $W$ a standard Brownian motion. Assume $U$ has a nondegenerate local minimum at $x_a$ with $U(x_a)=0$ and $U''(x_a)=\omega_a^2>0$, a nondegenerate local maximum at $x_b>x_a$ with $U(x_b)=E_b>0$ and $U''(x_b)=-\omega_b^2 < 0$, that $U' < 0$ on $(-\infty,x_a)$ and $U'>0$ on $(x_a,x_b)$, that $U(x)\to+\infty$ as $x\to-\infty$, and that there is $x_c>x_b$ with $U' < 0$ on $(x_b,x_c]$. Let $\tau$ be the first time with $x_t\ge x_c$ for the process started at $(x_a,0)$ and $k=1/\mathbb{E}[\tau]$. Define

$$
\kappa(\gamma)=\sqrt{1+\Bigl(\frac{\gamma}{2\omega_b}\Bigr)^2}-\frac{\gamma}{2\omega_b}=\frac{1}{\omega_b}\Bigl(\sqrt{\frac{\gamma^2}{4}+\omega_b^2}-\frac{\gamma}{2}\Bigr).
$$

Theorem. For fixed $\gamma>0$, as $T\downarrow 0$,

$$
k=\kappa(\gamma)\,\frac{\omega_a}{2\pi}\,e^{-E_b/(k_BT)}\,\bigl(1+o(1)\bigr)=\frac{\omega_a}{2\pi\omega_b}\Bigl(\sqrt{\frac{\gamma^2}{4}+\omega_b^2}-\frac{\gamma}{2}\Bigr)e^{-E_b/(k_BT)}\bigl(1+o(1)\bigr).
$$

The factor satisfies $0 < \kappa(\gamma) < 1$ for every $\gamma>0$, is strictly decreasing in $\gamma$, tends to 1 as $\gamma\to 0$, and satisfies $\kappa(\gamma)=\frac{\omega_b}{\gamma}\bigl(1+O(\omega_b^2/\gamma^2)\bigr)$ as $\gamma\to\infty$, recovering the Smoluchowski rate $\frac{\omega_a\omega_b}{2\pi\gamma}e^{-E_b/(k_BT)}$. The regime of validity in physical terms is $\gamma I(E_b)\gg k_BT$, where $I(E_b)$ is the well action at the barrier energy, which holds automatically as $T\downarrow 0$ at fixed $\gamma$.

## Context

Kramers' formula is the classic correction of transition-state theory for solvent friction: recrossings caused by collisions near the barrier top reduce the rate by $\kappa$, and at high friction the rate becomes inversely proportional to viscosity. It is the benchmark against which non-Markovian and turnover theories are compared.

## Depends on

None.

## Proof depends on

None.

## Expansion

Kramers linearizes the Klein–Kramers equation near the barrier top and seeks a stationary solution of the form $e^{-\beta H}\zeta(v-\mu(x-x_b))$, which leads to a one-dimensional diffusion problem in the combination $u=v-\mu(x-x_b)$ with $\mu$ the positive root of $\mu^2-\gamma\mu-\omega_b^2=0$ up to sign conventions, so that $\mu-\gamma=\omega_b\kappa$; matching to equilibrium in the well and computing the stationary flux over the population by Laplace's method gives the formula. A rigorous version for fixed $\gamma$ follows from potential theory for the nonreversible but generalized-reversible Langevin generator, capacity estimates near the saddle $(x_b,0)$ of the phase-space energy with the linearized drift having unique positive eigenvalue $\omega_b\kappa$, and the Eyring–Kramers formula for such diffusions. The properties of $\kappa$ are elementary calculus. Prerequisites are hypoelliptic Langevin generators and their mean exit times, capacity and variational principles for nonreversible diffusions, Laplace asymptotics in phase space, and elementary analysis of $\sqrt{1+y^2}-y$.

## Sources

- H. A. Kramers, Brownian motion in a field of force and the diffusion model of chemical reactions, Physica 7 (1940) 284–304. [doi:10.1016/s0031-8914(40)90098-2](https://doi.org/10.1016/s0031-8914%2840%2990098-2)
