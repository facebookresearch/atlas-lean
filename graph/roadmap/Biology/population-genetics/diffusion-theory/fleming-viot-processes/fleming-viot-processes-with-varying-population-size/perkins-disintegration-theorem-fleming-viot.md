# Perkins's disintegration theorem for super-Brownian motion and Fleming–Viot

This node covers E. A. Perkins's disintegration theorem (1992), which describes a Dawson–Watanabe superprocess, conditionally on its total-mass path, as a Fleming–Viot process. Let $(X_t)_{t \ge 0}$ be a Dawson–Watanabe superprocess with spatial motion generator $A$ and branching rate $\gamma > 0$, normalized so that for suitable test functions $\varphi$ the process $X_t(\varphi) - X_0(\varphi) - \int_0^t X_s(A\varphi)\,ds$ is a martingale with quadratic variation $\gamma \int_0^t X_s(\varphi^2)\,ds$ (super-Brownian motion when $A = \frac12\Delta$). Let $m_t = X_t(1)$ be its total mass, a Feller branching diffusion, let $\tau_0 = \inf\{t : m_t = 0\}$ be the extinction time, and let $Y_t = X_t / m_t$ be the normalized probability-measure process on $\{t < \tau_0\}$. Perkins proved that, conditionally on the whole total-mass path $(m_t)_{t \ge 0}$, the process $(Y_t)_{t < \tau_0}$ is a **time-inhomogeneous** Fleming–Viot process with motion generator $A$ and resampling rate $\gamma / m_t$ at time $t$: for suitable $\varphi$ and every $\varepsilon > 0$, the process

$$
N_t(\varphi) = Y_t(\varphi) - Y_0(\varphi) - \int_0^t Y_s(A\varphi)\,ds,
$$

stopped at the first time the mass falls to $\varepsilon$, is a martingale with respect to the filtration of $X$ enlarged by the whole path $(m_s)_{s \ge 0}$, with quadratic variation $\int_0^t \frac{\gamma}{m_s}\bigl(Y_s(\varphi^2) - Y_s(\varphi)^2\bigr)\,ds$. Equivalently, after the random time change $u = C(t) = \int_0^t m_s^{-1}\,ds$ (so $dt = m\,du$), the process $Z_u = Y_{C^{-1}(u)}$ has resampling rate $\gamma$ but the time-inhomogeneous motion generator $m_{C^{-1}(u)} A$. Neither clock gives a time-homogeneous Fleming–Viot process unless $A = 0$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Martingale-problem formulation of the Dawson–Watanabe superprocess $(X_t)$ on a Polish space $E$ with motion generator $A$ and total-mass Feller diffusion $m_t = X_t(1)$.
2. Analysis of the additive functional $C(t) = \int_0^t m_s^{-1}\,ds$ up to extinction $\tau_0$ and the normalized process $Y_t = X_t / m_t$.
3. Proof of Perkins's disintegration theorem: conditional on $(m_t)$, the normalized process $(Y_t)$ solves the time-inhomogeneous Fleming–Viot martingale problem with motion $A$ and resampling rate $\gamma / m_t$; equivalently, the time-changed process $Z_u = Y_{C^{-1}(u)}$ solves the Fleming–Viot martingale problem with resampling rate $\gamma$ and time-dependent motion $m_{C^{-1}(u)} A$.

## Sources

- E. A. Perkins, "Conditional Dawson–Watanabe processes and Fleming–Viot processes", in *Seminar on Stochastic Processes, 1991*, Progress in Probability, Vol. 29, Birkhäuser, Boston, 1992, 143–156.
- A. M. Etheridge, *An Introduction to Superprocesses*, University Lecture Series, Vol. 20, American Mathematical Society, Providence, 2000.
