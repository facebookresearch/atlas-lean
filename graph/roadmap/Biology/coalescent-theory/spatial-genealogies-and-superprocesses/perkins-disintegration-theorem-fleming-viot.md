# Perkins's disintegration theorem for super-Brownian motion and Fleming–Viot

This node covers E. A. Perkins's disintegration theorem (1991) establishing the exact pathwise and law-level correspondence between the Dawson–Watanabe superprocess (super-Brownian motion with fluctuating total mass) and the Fleming–Viot measure-valued population diffusion (with constant total mass $1$). Let $(X_t)_{t \ge 0}$ be a Dawson–Watanabe superprocess with spatial motion generator $A$ and branching rate $\gamma > 0$, let $m_t = X_t(1)$ be its total-mass Feller branching diffusion, and define the normalized probability-measure process $Y_t = X_t / m_t$ on $\{t < \tau_0\}$ (before extinction $\tau_0 = \inf\{t : m_t = 0\}$). Perkins proved that under the random time change $C(t) = \int_0^t m_s^{-1}\,ds$, the normalized process $Z_u = Y_{C^{-1}(u)}$ conditioned on the entire total-mass trajectory $(m_t)_{t \ge 0}$ has the exact law of the neutral Fleming–Viot process with spatial motion generator $A$ (and time-inhomogeneous generator when viewed on the original clock).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Martingale-problem formulation of the Dawson–Watanabe superprocess $(X_t)$ on a Polish space $E$ with motion generator $A$ and total-mass Feller diffusion $m_t = X_t(1)$.
2. Analysis of the additive functional $C(t) = \int_0^t m_s^{-1}\,ds$ up to extinction $\tau_0$ and the normalized process $Y_t = X_t / m_t$.
3. Proof of Perkins's disintegration theorem: conditional on $(m_t)$, the time-changed process $Z_u = Y_{C^{-1}(u)}$ solves the neutral Fleming–Viot martingale problem.

## Sources

- E. A. Perkins, "Conditional Dawson–Watanabe processes and Fleming–Viot processes", in *Seminar on Stochastic Processes, 1991*, Progress in Probability, Vol. 29, Birkhäuser, Boston, 1992, 143–156.
- A. M. Etheridge, *An Introduction to Superprocesses*, University Lecture Series, Vol. 20, American Mathematical Society, Providence, 2000.
