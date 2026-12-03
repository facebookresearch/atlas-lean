# Markov chain approximation of optimal harvesting and stocking under regime switching

**Model.** The population size $X(t) \ge 0$ lives in a random environment $\alpha(t)$, an irreducible continuous-time Markov chain on a finite set $\mathcal M = \{1,\dots,m_0\}$ with generator $Q = (q_{kl})$ (sudden environmental changes or catastrophes). A control $U(t) \in \mathcal U$, a compact interval containing both signs, harvests ($U > 0$) or stocks ($U < 0$):

$$dX(t) = \big[b(X(t), \alpha(t)) - U(t)\big]dt + \sigma(X(t), \alpha(t))\,dW(t).$$

Here $W$ is a standard Brownian motion independent of $\alpha$ (the source's Section 2). With discount rate $\delta > 0$ and net revenue $p(x, \alpha, u)$ (harvesting income minus stocking cost), the value function is

$$V(x, \alpha) = \sup_{U}\, E_{x,\alpha}\int_0^\infty e^{-\delta s}\, p\big(X(s), \alpha(s), U(s)\big)\,ds,$$

the supremum over admissible (relaxed) controls. Formally $V$ solves the coupled Hamilton–Jacobi–Bellman system

$$\max_{u\in\mathcal U}\Big[V'(x,\alpha)\big(b(x,\alpha) - u\big) + \tfrac12\sigma^2(x,\alpha)V''(x,\alpha) + \sum_{k}q_{\alpha k}V(x,k) + p(x,\alpha,u) - \delta V(x,\alpha)\Big] = 0,$$

which under regime switching has no closed-form solution.

**Assumptions.** $b(\cdot,\alpha)$ and $\sigma(\cdot,\alpha)$ are locally Lipschitz, the uncontrolled equation has a unique global solution from every $(x,\alpha)$, and $p(\cdot,\alpha,\cdot)$ is bounded and continuous.

**Theorem.** For $h > 0$ let $\{(X^h_n, \alpha^h_n)\}$ be the controlled Markov chain on $S_h \times \mathcal M$, $S_h = \{jh : j \in \mathbb Z_{\ge0}\}$, with the source's transition probabilities (A.2): with $Q_h(x,k,u) = \sigma^2(x,k) + h\,|b(x,k) - u| - h^2 q_{kk} + h$, from $(x,k)$ under control $u$ it moves to $(x+h,k)$ with probability $\bigl(\sigma^2(x,k)/2 + (b(x,k)-u)^+h\bigr)/Q_h$, to $(x-h,k)$ with probability $\bigl(\sigma^2(x,k)/2 + (b(x,k)-u)^-h\bigr)/Q_h$, to $(x,l)$, $l \ne k$, with probability $h^2q_{kl}/Q_h$, and stays at $(x,k)$ with probability $h/Q_h$, where $r^+ = \max(r,0)$ and $r^- = \max(-r,0)$. Its interpolation intervals are $\Delta t^h(x,k,u) = h^2/Q_h(x,k,u)$ (so $\sup \Delta t^h \to 0$), and $V^h$ is its value function, the supremum over admissible control sequences of $E\sum_n e^{-\delta t^h_n}p(X^h_n, \alpha^h_n, U^h_n)\Delta t^h_n$ with $t^h_n = \sum_{m<n}\Delta t^h_m$. This chain is locally consistent with the controlled switching diffusion (the source's Lemma A.1): writing $\Delta X^h_n = X^h_{n+1} - X^h_n$ and conditioning on the past with $X^h_n = x$, $\alpha^h_n = k$, $U^h_n = u$,

$$\begin{aligned}
\mathbb E\,\Delta X^h_n &= \big(b(x,k) - u\big)\Delta t^h + o(\Delta t^h), \qquad \mathrm{Var}\,\Delta X^h_n = \sigma^2(x,k)\Delta t^h + o(\Delta t^h),\\
\mathbb P(\alpha^h_{n+1} = l) &= q_{kl}\Delta t^h + o(\Delta t^h)\ \ (l \ne k), \qquad \mathbb P(\alpha^h_{n+1} = k) = 1 + q_{kk}\Delta t^h + o(\Delta t^h),\\
&\sup_{n,\omega}|\Delta X^h_n| \to 0 \quad (h \to 0).
\end{aligned}$$

Then for every $(x,\alpha) \in \mathbb R_+ \times \mathcal M$,

$$V^h(x, \alpha) \to V(x, \alpha) \qquad (h \to 0),$$

so a near-optimal harvesting–stocking policy of the chain is near-optimal for the diffusion. The source proves this convergence for the chain it constructs, not for every locally consistent chain. Within local consistency, the switching and jump-size conditions cannot be dropped: a chain that never changes regime matches the mean and variance conditions, and its values converge to those of the problem with the environment frozen, not to $V$. The same convergence holds in two extensions:

- *Uncertain price.* The per-unit price is $p_0(x, \alpha, u) + \Phi(t)$, where $d\Phi(t) = b_0(\Phi(t), \alpha(t))\,dt + \sigma_0(\Phi(t), \alpha(t))\,dw_0(t)$, $\Phi(0) = \varphi \ge 0$, with $w_0$ a Brownian motion independent of $W$; the revenue rate is $\big(p_0(X, \alpha, U) + \Phi\big)U$, as in (3.3) of the source. If the assumptions above hold, $b_0(\cdot, \alpha)$ and $\sigma_0(\cdot, \alpha)$ are locally Lipschitz, and the price equation has a unique solution with $\Phi(t) \ge 0$ and $\sup_{t\ge0}E|\Phi(t)| < \infty$, then the value functions of the source's chains on $(\Phi, X, \alpha)$ with transition probabilities (A.6) converge to the value function $\hat V(\varphi, x, \alpha)$. That chain is built as above on a grid of mesh $h$ in $(\phi, x)$, with $\sigma_0^2 + h|b_0|$ added to $Q_h$, additional moves $\phi \to \phi \pm h$ with probabilities $\bigl(\sigma_0^2/2 + b_0^\pm h\bigr)/Q_h$ and $\Delta t^h = h^2/Q_h$; it is locally consistent in the sense of the source's Appendix A, uncertain-price subsection (the conditions above, the analogous mean and variance conditions for $\Delta\Phi^h_n$ with $b_0$ and $\sigma_0^2$, and $\sup_{n,\omega}(|\Delta X^h_n| + |\Delta\Phi^h_n|) \to 0$).
- *Seasonality.* If $b(t, x, \alpha)$, $\sigma(t, x, \alpha)$ and $p(t, x, \alpha, u)$ are locally Lipschitz (for $b, \sigma$), bounded and continuous (for $p$), periodic in $t$ with period $T > 0$, and the uncontrolled system has a unique global solution from every $(\gamma, x, \alpha) \in [0, T) \times \mathbb R_+ \times \mathcal M$, then the value functions of the source's chains (A.8) on $(\gamma, X, \alpha)$, as $h = (h_1, h_2) \to 0$ with $T$ a multiple of $h_1$, converge for every such initial state. That chain has time step $\Delta t^h = h_1$, the phase advancing by $h_1$ modulo $T$ at every step; from $(\gamma, x, k)$ it moves to $x \pm h_2$ with probabilities $\bigl(\sigma^2(\gamma,x,k)/2 + (b(\gamma,x,k)-u)^\pm h_2\bigr)h_1/h_2^2$, switches to $l \ne k$ with probability $h_1q_{kl}$, and otherwise keeps $x$ and $k$ (with $h_1$ small enough relative to $h_2^2$ that these are probabilities); it is locally consistent in the sense of the source's Appendix A, seasonality subsection (the conditions above with the time-dependent coefficients and vanishing increments).

## Proof sketch

This is the Kushner–Dupuis Markov chain approximation method. Local consistency makes the piecewise-constant interpolations of the chain, together with relaxed controls, tight; every weak limit is a solution of the controlled switching diffusion under some relaxed control, and the interpolated switching process converges weakly to the Markov chain with generator $Q$. Upper and lower bounds then follow: $\limsup_h V^h \le V$ because limits of chain-optimal controls are admissible for the diffusion, and $\liminf_h V^h \ge V$ by approximating any $\varepsilon$-optimal diffusion control by piecewise-constant controls realizable on the chain. Numerically, the method shows how random switching and seasonality shift the optimal policy between harvesting and stocking regimes.

## Sources

- Alexandru Hening, Ky Quan Tran and Sergiu C. Ungureanu, "The effects of random and seasonal environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology* 84 (2022), 41, <https://doi.org/10.1007/s00285-022-01750-2>. Preprint version: arXiv:2109.13169 (2021), standing assumptions, HJB equation, local consistency lemma, Theorem 2.4 (regime switching), Theorem 3.1 (uncertain price, Section 3.2) and Theorem 3.2 (seasonality, Section 3.3), <https://doi.org/10.48550/arXiv.2109.13169>.
