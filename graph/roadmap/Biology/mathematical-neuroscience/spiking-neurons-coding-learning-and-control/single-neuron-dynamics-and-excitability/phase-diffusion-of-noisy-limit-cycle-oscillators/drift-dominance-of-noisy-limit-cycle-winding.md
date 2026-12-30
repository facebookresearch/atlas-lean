# Drift dominance of noisy limit-cycle winding

This page concerns a stable limit cycle of an ordinary differential equation perturbed by small Itô noise of size $\varepsilon$, observed over times much longer than $\varepsilon^{-2}$ but shorter than exponential in $\varepsilon^{-2}$. It asks how the number of turns the noisy trajectory makes around the cycle compares with the noiseless count.

**Setting.** Let $F: \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ and suppose $\dot x = F(x)$ has a hyperbolic, locally stable limit cycle $M = \{q_t : t \in [0,T)\}$ of period $T$ with basin $W$; assume moreover that $F$ is $C^2$ on a neighbourhood $\{x : \operatorname{dist}(x, M) < \delta\}$ of $M$ for some $\delta > 0$.

Here $t \mapsto q_t$ is a $T$-periodic solution of $\dot x = F(x)$, $\|x\| = \max_j |x_j|$, and $\operatorname{dist}(x, M) = \inf_{y \in M}\|x - y\|$ is the distance from $x$ to $M$. Write $\Phi(x,t)$ for the solution of $\dot x = F(x)$ at time $t$ started from $x$, $DF$ for the Jacobian matrix of $F$, and $\Pi(t,s)$ for the matrix solution of $\partial_t \Pi(t,s) = DF(q_t)\Pi(t,s)$ with $\Pi(s,s) = I_d$. The cycle is hyperbolic and locally stable when the eigenvalue $1$ of the one-period matrix $\Pi(s+T,s)$, whose eigenvector is $F(q_s)$, has algebraic and geometric multiplicity one and all other eigenvalues of $\Pi(s+T,s)$ have modulus less than $1$. This does not depend on $s$, and then trajectories started near $M$ approach $M$ exponentially fast. The basin $W$ is the open set of points $y$ with $\operatorname{dist}(\Phi(y,t), M) \to 0$ as $t \to \infty$.

Every $y \in W$ lies on a unique isochron $W(q_t)$ (the stable fibre of $q_t$, that is the set of points $y$ with $\|\Phi(y,s) - q_{t+s}\| \to 0$ as $s \to \infty$, a $(d-1)$-dimensional manifold transverse to $F$ and of the same regularity as $F$); its *asymptotic phase* $\theta(y) \in \mathbb{R}/T\mathbb{Z}$ is that $t$, and the deterministic flow moves $\theta$ at unit speed. Add small noise:

$$dX^\varepsilon_t = F(X^\varepsilon_t)\,dt + \varepsilon\,G(X^\varepsilon_t)\,dB_t,$$

understood in the Itô sense, with $\varepsilon > 0$, $G$ locally Lipschitz, $d \times m$-matrix valued, and $B$ an $m$-dimensional standard Brownian motion. Let $\tau_{\varepsilon,W} = \inf\{t \ge 0 : X^\varepsilon_t \notin W\}$ be the exit time from $W$, and $\tilde\theta^\varepsilon_t$ the continuous lift of $\theta\big(X^\varepsilon_{\cdot\wedge\tau_{\varepsilon,W}}\big)$ evaluated at time $\varepsilon^{-2}t$. Here $\tilde\vartheta^\varepsilon(s)$ is the continuous lift of $\theta\big(X^\varepsilon_{\cdot\wedge\tau_{\varepsilon,W}}\big)$ at the unscaled time $s$, so that $\tilde\theta^\varepsilon_t = \tilde\vartheta^\varepsilon(\varepsilon^{-2}t)$.

The continuous lift of a continuous map $f: [0,\infty) \to \mathbb{R}/T\mathbb{Z}$ is the unique continuous $\tilde f: [0,\infty) \to \mathbb{R}$ with $\tilde f(0) \in [0,T)$ and $\tilde f(s) \bmod T = f(s)$ for every $s$. $\lfloor r \rfloor$ is the lower integer part of a real number $r$, $(t_\varepsilon)$ is a family of positive times, and limits are taken as $\varepsilon \to 0$. With $D^2\theta(q)$ the matrix of second partial derivatives of $\theta$ at $q$ (the Hessian), $A^{\top}$ the transpose of a matrix $A$ and $\mathrm{tr}$ the trace, the noise-induced drift is

$$b = \frac1{2T}\int_0^T \mathrm{tr}\big(G(q_s)G(q_s)^{\top}D^2\theta(q_s)\big)\,ds.$$

**Theorem.** Assume $X_0^\varepsilon \to x_0 \in W$ in probability. *Drift dominance on longer time scales.* There is $c > 0$ such that if $\varepsilon^2 t_\varepsilon \to \infty$ and $e^{-c\varepsilon^{-2}}t_\varepsilon \to 0$, then the winding number $\mathcal{W}_\varepsilon(t) = \lfloor \tilde\vartheta^\varepsilon(t)/T \rfloor$ for $t < \tau_{\varepsilon,W}$, with $\mathcal{W}_\varepsilon(t) = \infty$ for $t \ge \tau_{\varepsilon,W}$, satisfies, in probability,

$$\lim_{\varepsilon\to 0}\frac{\mathcal{W}_\varepsilon(t_\varepsilon) - t_\varepsilon/T}{\varepsilon^2 t_\varepsilon/T} = b.$$

## Depends on

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md): the basin of a hyperbolically stable periodic orbit, the asymptotic phase on it and the isochrons.

## Proof depends on

- [Brownian dephasing near a noisy limit cycle](brownian-dephasing-near-a-noisy-limit-cycle.md): the phase limit on the time scale $\varepsilon^{-2}$, adapted to longer times.
- [Noisy trajectories stay near the limit cycle](noisy-trajectories-stay-near-the-limit-cycle.md): proximity to the cycle over the longer times.

## Expansion

This page is not ready: its statement rests on G. Giacomin, C. Poquet and A. Shapira (arXiv:1512.04436), and the setting (the max-norm convention and the definitions of hyperbolic local stability, the basin, isochrons, the asymptotic phase and the continuous lift) and the theorem have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (Section 2 (set-up), Theorem 2.6), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- Giambattista Giacomin, Christophe Poquet and Assaf Shapira, "Small noise and long time phase diffusion in stochastic limit cycle oscillators", *Journal of Differential Equations* 264 (2018), 1019–1049, <https://doi.org/10.1016/j.jde.2017.09.029>. Preprint version: arXiv:1512.04436 (2015), Section 2 (set-up), Theorem 2.6, <https://doi.org/10.48550/arXiv.1512.04436>.
