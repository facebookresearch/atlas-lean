# Noisy trajectories stay near the limit cycle

This page concerns a stable limit cycle of an ordinary differential equation perturbed by small Itô noise of size $\varepsilon$. It asks whether a noisy trajectory that starts very close to the cycle stays close to it with high probability, and for how long.

**Setting.** Let $F: \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ and suppose $\dot x = F(x)$ has a hyperbolic, locally stable limit cycle $M = \{q_t : t \in [0,T)\}$ of period $T$; assume moreover that $F$ is $C^2$ on a neighbourhood $\{x : \operatorname{dist}(x, M) < \delta\}$ of $M$ for some $\delta > 0$.

Here $t \mapsto q_t$ is a $T$-periodic solution of $\dot x = F(x)$, $\|x\| = \max_j |x_j|$, and $\operatorname{dist}(x, M) = \inf_{y \in M}\|x - y\|$ is the distance from $x$ to $M$. Write $DF$ for the Jacobian matrix of $F$ and $\Pi(t,s)$ for the matrix solution of $\partial_t \Pi(t,s) = DF(q_t)\Pi(t,s)$ with $\Pi(s,s) = I_d$. The cycle is hyperbolic and locally stable when the eigenvalue $1$ of the one-period matrix $\Pi(s+T,s)$, whose eigenvector is $F(q_s)$, has algebraic and geometric multiplicity one and all other eigenvalues of $\Pi(s+T,s)$ have modulus less than $1$. This does not depend on $s$, and then trajectories started near $M$ approach $M$ exponentially fast. Add small noise:

$$dX^\varepsilon_t = F(X^\varepsilon_t)\,dt + \varepsilon\,G(X^\varepsilon_t)\,dB_t,$$

understood in the Itô sense, with $\varepsilon > 0$, $G$ locally Lipschitz, $d \times m$-matrix valued, and $B$ an $m$-dimensional standard Brownian motion. $\mathbb{P}$ denotes probability, and "for all small $\varepsilon$" means for all $\varepsilon$ in some interval $(0, \varepsilon_0)$.

**Proposition.** In addition (Proposition 4.1 of the source), if $\operatorname{dist}(X^\varepsilon_0, M) \le \varepsilon^{\beta_0}$ for some $\beta_0 \in (0,1)$ and all small $\varepsilon$, then for every $\beta_1 \in (0, \beta_0)$ and every positive $\zeta < 2(1 - \beta_1)$,

$$\lim_{\varepsilon \to 0}\mathbb{P}\Big(\sup_{t \in [0, \exp(\varepsilon^{-\zeta})]}\operatorname{dist}(X^\varepsilon_t, M) \le \varepsilon^{\beta_1}\Big) = 1.$$

This is a statement in probability, not about every trajectory: without noise a trajectory that starts within a small distance $\delta$ of $M$ never leaves the set $\{x : \operatorname{dist}(x, M) < c_F\delta\}$, for some constant $c_F \ge 1$, and the source notes that this deterministic confinement near $M$ "is no longer true in the stochastic setting".

## Sources

- Giambattista Giacomin, Christophe Poquet and Assaf Shapira, "Small noise and long time phase diffusion in stochastic limit cycle oscillators", *Journal of Differential Equations* 264 (2018), 1019–1049, <https://doi.org/10.1016/j.jde.2017.09.029>. Preprint version: arXiv:1512.04436 (2015), Proposition 4.1 (Section 4), <https://doi.org/10.48550/arXiv.1512.04436>.
