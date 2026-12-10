# Speed of broken Brownian ratchet Model II

Model II approximates the broken Brownian ratchet for protein translocation. It assumes that the bound ratcheting molecules below the blocking one are always in Poisson equilibrium. This page answers the question of the long-time translocation speed of Model II, including the case without dissociation.

**Model II (Poisson-equilibrium approximation).** The translocated length $\widetilde X_t$ performs a Brownian motion, started at $\widetilde X_0=x_0\ge0$, reflected at a moving lower boundary $\widetilde R_t\le\widetilde X_t$ with $\widetilde R_0=0$, which is the position of the active blocking molecule. New molecules bind between $\widetilde R_t$ and $\widetilde X_t$ at rate $\gamma>0$ per unit length and time, and a newly bound molecule becomes the boundary. When the active blocking molecule dissociates (after an $\mathrm{Exp}(\delta)$ time, that is, an exponentially distributed time with rate $\delta\ge0$), the boundary jumps down by an independent $\mathrm{Exp}(\gamma/\delta)$ amount, an exponentially distributed length with rate $\gamma/\delta$. This reflects a Poisson equilibrium of bound molecules of density $\gamma/\delta$ below it.

Here $A$ and $B$ are real functions of $z\ge0$, and $\mathrm{Ai}$ is the Airy function, the solution of $u''(z)=z\,u(z)$ that goes to $0$ as $z\to\infty$.

**Theorem (speed of Model II).** Almost surely,

$$\lim_{t\to\infty}\frac{\widetilde X_t}{t}=-\frac{A'(0)}{2A(0)},$$

where $(A,B)$ solves

$$A''(z)=-2\delta B(z)+2\gamma zA(z),\qquad B'(z)=-A'(z)-\frac\gamma\delta B(z),$$

with $A(0)=\tfrac12$, $B(0)=0$, and $A$ strictly decreasing to $0$ as $z\to\infty$. For $\delta=0$, $A(z)=\mathrm{Ai}\big((2\gamma)^{1/3}z\big)/(2\mathrm{Ai}(0))$ and the speed is $-\frac{\mathrm{Ai}'(0)}{2\mathrm{Ai}(0)}(2\gamma)^{1/3}$, with $\mathrm{Ai}$ the Airy function.

## Expansion

Between boundary changes the gap $\widetilde X_t-\widetilde R_t$ is a reflected Brownian motion, and a new molecule binds in the gap with killing rate $\gamma(\widetilde X_t-\widetilde R_t)$. This links the increment law to Brownian motion killed at a rate proportional to its position. The stationary increment distribution at jump times is described by the ODE system, whose $\delta=0$ case is the Airy equation $A''=2\gamma zA$. Simulations show Models I and II have nearly equal speeds.

## Sources

- A. Depperschmidt, N. Ketterer, P. Pfaffelhuber, "Realistic extensions of a Brownian ratchet for protein translocation", arXiv:1107.5219: Section 2, theorem "Speed of the broken Brownian ratchet, Model II" and the following remark, item 3 ($\delta=0$ Airy case). <https://doi.org/10.48550/arXiv.1107.5219> Published version: Journal of Mathematical Biology (2012), as *A Brownian ratchet for protein translocation including dissociation of ratcheting molecules*, <https://doi.org/10.1007/s00285-012-0519-8>.
