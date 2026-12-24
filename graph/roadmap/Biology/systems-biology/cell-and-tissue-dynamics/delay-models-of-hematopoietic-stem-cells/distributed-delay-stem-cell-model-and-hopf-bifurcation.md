# Distributed-delay stem cell model and Hopf bifurcation

**Model.** The resting pluripotent stem cell density $x(t)$ satisfies

$$x'(t)=-\bigl(\delta+\beta(x(t))\bigr)x(t)+\frac{2}{\tau-\tau_{\min}}\int_{\tau_{\min}}^{\tau}\beta(x(t-r))\,x(t-r)\,dr,$$

where $\delta>0$ is the loss rate by death and differentiation, cells re-enter the cell cycle at the Hill rate $\beta(x)=\beta_0\theta^n/(\theta^n+x^n)$, and the cell-cycle duration is uniformly distributed on $[\tau_{\min},\tau]$; each dividing cell returns two daughters.

**Theorems.**
1. A positive equilibrium exists iff $\beta_0>\delta>0$, and then $x^*=\theta(\beta_0/\delta-1)^{1/n}$.
2. If $\beta_0<\delta$, the trivial equilibrium is globally stable.
3. Take $\tau_{\min}=0$. If $n(\beta_0-\delta)/\beta_0\le1$, then $x^*$ is locally asymptotically stable for every $\tau$; it remains so for every $\tau$ when $1<n(\beta_0-\delta)/\beta_0<\frac{2(1-u_0)}{1-2u_0}$, where $u_0=\min_{x\ge0}\frac{\sin x}{x}\in(-1,0)$.
4. *(Hopf bifurcation.)* Let $h(x)=\frac{2(1-x)}{1-2x}$ for $x\in[-1,\tfrac12)$, with $h(1)=+\infty$. Let $0=x_0<x_1<x_2<\cdots$ be the nonnegative solutions of $x=\tan x$. Under the condition $h(u_0)<n(\beta_0-\delta)/\beta_0$ and $\delta+\beta^*\ne0$, where $\beta^*=\frac{d}{dx}(\beta(x)x)|_{x^*}$, the characteristic equation has finitely many crossing pairs $(\tau_c,\omega_c)$ (pairs of purely imaginary roots $\pm i\omega_c$ at $\tau=\tau_c$), and a Hopf bifurcation occurs at $\tau_0:=\min\{\tau_c:\ \omega_c\tau_c\ne x_k\text{ for all }k\}$: $x^*$ is locally asymptotically stable for $0\le\tau<\tau_0$ and unstable on $[\tau_0,\tau_l]$, with $\tau_l$ the largest destabilizing crossing (the largest $\tau_c$ with $\omega_c\tau_c\in(x_{2k},x_{2k+1})$ for some $k$). The source's Theorem 4.1 prints the hypothesis as $h(u_0)\le n\frac{\beta_0-\delta}{\beta_0}$. The page uses the strict inequality because in the boundary case $h(u_0)=n(\beta_0-\delta)/\beta_0$ the only crossing has $\omega\tau=x_1$, where the root is simple but $d\,\mathrm{Re}\,\lambda/d\tau=0$, so Proposition 4.2 gives no transversal crossing (by Remark 1 after Proposition 4.2 of the source, a root with $\omega_c\tau_c=x_k$ is non-simple only if $\tau_c=-2/(\delta+\beta^*)$, which is negative here because $(\delta+\beta^*)/(2\beta^*)=u_0<0$ and $\delta>0$ force $\beta^*<0<\delta+\beta^*$), so the minimum defining $\tau_0$ is over an empty set.
5. For $\delta=0.05\,\mathrm{d}^{-1}$, $\beta_0=1.77\,\mathrm{d}^{-1}$ and $n=3$ there is a unique bifurcation value $\tau_c\approx18$ days, beyond which $x^*$ is unstable; the bifurcating periodic solution has period close to $46$ days, the time scale of periodic hematological diseases.

## Expansion

Linearizing at $x^*$ with $\tau_{\min}=0$ gives a characteristic equation of the form $\lambda+\delta+\beta^*=2\beta^*\frac{1-e^{-\lambda\tau}}{\lambda\tau}$; purely imaginary roots $\lambda=i\omega$ lead to the equations $\sin$ and $\cos$ of $\omega\tau$ whose solvability is controlled by the extrema of $\sin x/x$, which is where $u_0$ and the points $x_k$ enter. Delay-independent stability holds when the right-hand side cannot balance the left for real frequencies. At each crossing the sign of $d\operatorname{Re}\lambda/d\tau$ is determined by which interval $(x_k,x_{k+1})$ contains $\omega_c\tau_c$, giving destabilizing and restabilizing crossings and the Hopf bifurcation at the first destabilizing one.

## Depends on

- [Solutions of the uniformly distributed stem cell equation](../is-solution.md)
- [Lyapunov stability for delay equations](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable-2.md)
- [Local asymptotic stability for delay equations](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-locally-asymptotically-stable.md)

## Proof depends on

- [Existence threshold for a positive equilibrium](../exists-positive-equilibrium-iff.md)
- [Positive equilibrium formula](../positive-equilibrium-iff.md)
- [Derivative of the entry flux at a positive equilibrium](../has-deriv-at-entry-flux.md)
- Global stability of the zero solution for subcritical entry rates.
- Linearized stability and instability for nonlinear distributed-delay equations.
- Characteristic roots and transversal crossings for the uniform delay kernel.
- Hopf bifurcation for distributed-delay equations.
- Bounds on the critical delay and oscillation period for the stated parameters.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Stability and Hopf bifurcation in a mathematical model of pluripotent stem cell dynamics", arXiv:0904.2491 (2009), Section 2 (model, Proposition 2.1, parameter values), Theorems 3.1–3.3, Lemma 4.1, Propositions 4.1–4.2, Theorem 4.1 and Corollary 4.1, <https://doi.org/10.48550/arXiv.0904.2491>.
