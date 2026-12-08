# Brownian dephasing near a noisy limit cycle

This page concerns a stable limit cycle of an ordinary differential equation perturbed by small Itô noise of size $\varepsilon$. It asks how the noisy trajectory and its asymptotic phase behave on the time scale $\varepsilon^{-2}$: how close the trajectory stays to the noiseless one and to the cycle, and what law the phase lag behind the noiseless rotation has.

**Setting.** Let $F: \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ and suppose $\dot x = F(x)$ has a hyperbolic, locally stable limit cycle $M = \{q_t : t \in [0,T)\}$ of period $T$ with basin $W$; assume moreover that $F$ is $C^2$ on a neighbourhood $\{x : \operatorname{dist}(x, M) < \delta\}$ of $M$ for some $\delta > 0$.

Here $t \mapsto q_t$ is a $T$-periodic solution of $\dot x = F(x)$, $\|x\| = \max_j |x_j|$, and $\operatorname{dist}(x, M) = \inf_{y \in M}\|x - y\|$ is the distance from $x$ to $M$. Write $\Phi(x,t)$ for the solution of $\dot x = F(x)$ at time $t$ started from $x$, $DF$ for the Jacobian matrix of $F$, and $\Pi(t,s)$ for the matrix solution of $\partial_t \Pi(t,s) = DF(q_t)\Pi(t,s)$ with $\Pi(s,s) = I_d$. The cycle is hyperbolic and locally stable when the eigenvalue $1$ of the one-period matrix $\Pi(s+T,s)$, whose eigenvector is $F(q_s)$, has algebraic and geometric multiplicity one and all other eigenvalues of $\Pi(s+T,s)$ have modulus less than $1$. This does not depend on $s$, and then trajectories started near $M$ approach $M$ exponentially fast. The basin $W$ is the open set of points $y$ with $\operatorname{dist}(\Phi(y,t), M) \to 0$ as $t \to \infty$.

Every $y \in W$ lies on a unique isochron $W(q_t)$ (the stable fibre of $q_t$, that is the set of points $y$ with $\|\Phi(y,s) - q_{t+s}\| \to 0$ as $s \to \infty$, a $(d-1)$-dimensional manifold transverse to $F$ and of the same regularity as $F$); its *asymptotic phase* $\theta(y) \in \mathbb{R}/T\mathbb{Z}$ is that $t$, and the deterministic flow moves $\theta$ at unit speed. Add small noise:

$$dX^\varepsilon_t = F(X^\varepsilon_t)\,dt + \varepsilon\,G(X^\varepsilon_t)\,dB_t,$$

understood in the Itô sense, with $\varepsilon > 0$, $G$ locally Lipschitz, $d \times m$-matrix valued, and $B$ an $m$-dimensional standard Brownian motion. Let $\tau_{\varepsilon,W} = \inf\{t \ge 0 : X^\varepsilon_t \notin W\}$ be the exit time from $W$, $x_t = \Phi(x_0,t)$ the noiseless trajectory from $x_0$, and $\tilde\theta^\varepsilon_t$ the continuous lift of $\theta\big(X^\varepsilon_{\cdot\wedge\tau_{\varepsilon,W}}\big)$ evaluated at time $\varepsilon^{-2}t$.

The continuous lift of a continuous map $f: [0,\infty) \to \mathbb{R}/T\mathbb{Z}$ is the unique continuous $\tilde f: [0,\infty) \to \mathbb{R}$ with $\tilde f(0) \in [0,T)$ and $\tilde f(s) \bmod T = f(s)$ for every $s$. For a real number $r$, $q_r$ means $q_{r \bmod T}$. $D\theta(q)$ is the row vector of first partial derivatives of $\theta$ at $q$, $D^2\theta(q)$ is the matrix of its second partial derivatives (the Hessian), $A^{\top}$ is the transpose of a matrix $A$ and $\mathrm{tr}$ is the trace. Limits are taken as $\varepsilon \to 0$: $s_\varepsilon = o(\varepsilon^{-2})$ means $\varepsilon^2 s_\varepsilon \to 0$, $\eta_\varepsilon = o(1)$ means $\eta_\varepsilon \to 0$, and $\log$ is the natural logarithm. Convergence in law in $C^0([0,t_f])$ is weak convergence of laws on the continuous functions on $[0,t_f]$ with the supremum norm.

**Theorem.** Assume $X_0^\varepsilon \to x_0 \in W$ in probability and fix $t_f > 0$. *Proximity and phase limit on the time scale $\varepsilon^{-2}$.* For every $s_\varepsilon = o(\varepsilon^{-2})$ there is $\eta_\varepsilon = o(1)$, and for every $\beta \in (0,1)$ there is $c_\beta > 0$, such that with probability tending to $1$,

$$\sup_{s \le s_\varepsilon}\|X^\varepsilon_s - x_s\| \le \eta_\varepsilon, \qquad \sup_{t \in [c_\beta\varepsilon^2|\log\varepsilon|,\, t_f]}\big\|X^\varepsilon_{\varepsilon^{-2}t} - q_{\tilde\theta^\varepsilon_t}\big\| \le \varepsilon^\beta,$$

and the dephasing $\big(\tilde\theta^\varepsilon_t - \theta(x_0) - \varepsilon^{-2}t\big)_{t \in [0,t_f]}$ converges in law in $C^0([0,t_f])$ to $\sigma w_t + bt$, with $w$ a standard Brownian motion and

$$\sigma^2 = \frac1T\int_0^T D\theta(q_s)\,G(q_s)G(q_s)^{\top}D\theta(q_s)^{\top}\,ds, \qquad b = \frac1{2T}\int_0^T \mathrm{tr}\big(G(q_s)G(q_s)^{\top}D^2\theta(q_s)\big)\,ds.$$

## Proof sketch

In isochron coordinates the deterministic dynamics is a rigid rotation, and Itô's formula applied to $\theta(X^\varepsilon)$ gives $d\theta = dt + \varepsilon\,D\theta\,G\,dB + \frac{\varepsilon^2}{2}\mathrm{tr}(GG^\top D^2\theta)\,dt$. On the time scale $\varepsilon^{-2}$ the martingale part accumulates variance $\sigma^2$ per unit time and the Itô correction a drift $b$, both averaged over one turn of the cycle because the process stays $\varepsilon^\beta$-close to $M$. Phase reduction of this kind underlies the analysis of noisy neural, circadian and other biological rhythms.

## Sources

- Giambattista Giacomin, Christophe Poquet and Assaf Shapira, "Small noise and long time phase diffusion in stochastic limit cycle oscillators", *Journal of Differential Equations* 264 (2018), 1019–1049, <https://doi.org/10.1016/j.jde.2017.09.029>. Preprint version: arXiv:1512.04436 (2015), Theorem 2.3 (Section 2), <https://doi.org/10.48550/arXiv.1512.04436>.
