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

The source defines $\mathcal{W}_\varepsilon(t)$ as "the lower integer part of $\tilde\theta^\varepsilon/T$", with $\tilde\theta^\varepsilon$ its notation for the lift at time $\varepsilon^{-2}t$; read literally, $\mathcal{W}_\varepsilon(t_\varepsilon) \approx \varepsilon^{-2}t_\varepsilon/T$ and the ratio above would diverge like $\varepsilon^{-4}$, so the lift at time $t$ is meant: over times $t_\varepsilon$ in the theorem's range the phase advances by $t_\varepsilon + b\varepsilon^2 t_\varepsilon + o_{\mathbb P}(\varepsilon^2 t_\varepsilon)$ (Theorem 2.6).

## Proof sketch

Itô's formula applied to $\theta(X^\varepsilon)$ gives $d\theta = dt + \varepsilon\,D\theta\,G\,dB + \frac{\varepsilon^2}{2}\mathrm{tr}(GG^\top D^2\theta)\,dt$, with $D\theta$ the row vector of first partial derivatives of $\theta$. On times $t_\varepsilon \gg \varepsilon^{-2}$ the fluctuations grow like $\sqrt{t_\varepsilon}$ while the drift grows like $t_\varepsilon$, so the frequency shift $\varepsilon^2 b/T$ dominates; the exponential upper bound is the exit time from the basin.

## Sources

- Giambattista Giacomin, Christophe Poquet and Assaf Shapira, "Small noise and long time phase diffusion in stochastic limit cycle oscillators", *Journal of Differential Equations* 264 (2018), 1019–1049, <https://doi.org/10.1016/j.jde.2017.09.029>. Preprint version: arXiv:1512.04436 (2015), Theorem 2.6 (Section 2), <https://doi.org/10.48550/arXiv.1512.04436>.
