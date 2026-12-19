# Esposito-Van den Broeck Decomposition of Entropy Production

For a driven Markov jump process, total stochastic entropy production splits into an adiabatic (housekeeping) and a nonadiabatic part, and each of the three quantities obeys its own integral fluctuation theorem, so each is nonnegative on average.

Let $X$ be finite, $\tau>0$, and $\lambda:[0,\tau]\to\Lambda$ piecewise $C^{1}$. For each $\lambda$ let $w_{\lambda}(y\to x)$, $x\ne y$, be rates, continuous in $\lambda$, with $w_{\lambda}(y\to x)>0$ iff $w_{\lambda}(x\to y)>0$, defining an irreducible chain with unique stationary distribution $\pi_{\lambda}>0$. Let $x(t)$ be the chain with rates $w_{\lambda(t)}$ and initial law $p_{0}$ with $p_{0}(x)>0$ for all $x$; write $p(x,t)$ for its law. For a trajectory with jumps $x_{j}^{-}\to x_{j}^{+}$ at times $t_{j}$, writing $w_{j}^{\pm}=w_{\lambda(t_{j})}(x_{j}^{\mp}\to x_{j}^{\pm})$ and $\pi_{j}^{\pm}=\pi_{\lambda(t_{j})}(x_{j}^{\pm})$, define $\Delta s_{\mathrm{sys}}=\ln p(x(0),0)-\ln p(x(\tau),\tau)$ and

$$
\Delta s_{\mathrm{tot}}=\Delta s_{\mathrm{sys}}+\sum_{j}\ln\frac{w_{j}^{+}}{w_{j}^{-}},\qquad
\Delta s_{\mathrm{a}}=\sum_{j}\ln\frac{w_{j}^{+}\,\pi_{j}^{-}}{w_{j}^{-}\,\pi_{j}^{+}},\qquad
\Delta s_{\mathrm{na}}=\Delta s_{\mathrm{sys}}+\sum_{j}\ln\frac{\pi_{j}^{+}}{\pi_{j}^{-}} .
$$

Then $\Delta s_{\mathrm{tot}}=\Delta s_{\mathrm{a}}+\Delta s_{\mathrm{na}}$ pathwise, and

$$
\mathbb{E}\big[e^{-\Delta s_{\mathrm{tot}}}\big]=\mathbb{E}\big[e^{-\Delta s_{\mathrm{a}}}\big]=\mathbb{E}\big[e^{-\Delta s_{\mathrm{na}}}\big]=1 .
$$

Consequently $\mathbb{E}[\Delta s_{\mathrm{tot}}]\ge0$, $\mathbb{E}[\Delta s_{\mathrm{a}}]\ge0$ and $\mathbb{E}[\Delta s_{\mathrm{na}}]\ge0$.

## Context

The decomposition separates the dissipation needed to maintain a nonequilibrium steady state from the dissipation caused by driving or relaxation, a distinction central to the thermodynamics of driven chemical networks and molecular machines.

## Depends on

None.

## Proof depends on

None.

## Expansion

Each identity is a change of path measure. For $\Delta s_{\mathrm{tot}}$, compare with the time-reversed process (reversed protocol, initial law $p(\cdot,\tau)$); for $\Delta s_{\mathrm{a}}$, compare with the dual chain with rates $\tilde w_{\lambda}(y\to x)=w_{\lambda}(x\to y)\pi_{\lambda}(x)/\pi_{\lambda}(y)$, same time direction and same initial law, whose escape rates coincide with the original ones by stationarity; for $\Delta s_{\mathrm{na}}$, compare with the time-reversed dual process. Key sub-lemmas: the explicit Radon-Nikodym density of two jump-process path measures with the same jump graph, the equality of escape rates of a chain and its dual, positivity of $p(\cdot,t)$ for all $t$ from positivity of $p_{0}$ and irreducibility, and Jensen's inequality for the mean statements. The pathwise sum rule is algebraic cancellation of the $\pi$ factors.

## Sources

- [M. Esposito and C. Van den Broeck, Three detailed fluctuation theorems, Phys. Rev. Lett. 104 (2010) 090601](https://doi.org/10.1103/PhysRevLett.104.090601)
