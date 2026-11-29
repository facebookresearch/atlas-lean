# Markov chain approximation of optimal harvesting and stocking under regime switching

**Model.** The population size $X(t) \ge 0$ lives in a random environment $\alpha(t)$, a continuous-time Markov chain on a finite set $\mathcal M = \{1,\dots,m_0\}$ with generator $Q = (q_{kl})$ (sudden environmental changes or catastrophes). A control $U(t) \in \mathcal U$, a compact interval containing both signs, harvests ($U > 0$) or stocks ($U < 0$):

$$dX(t) = \big[b(X(t), \alpha(t)) - U(t)\big]dt + \sigma(X(t), \alpha(t))\,dW(t).$$

With discount rate $\delta > 0$ and net revenue $p(x, \alpha, u)$ (harvesting income minus stocking cost), the value function is

$$V(x, \alpha) = \sup_{U}\, E_{x,\alpha}\int_0^\infty e^{-\delta s}\, p\big(X(s), \alpha(s), U(s)\big)\,ds,$$

the supremum over admissible (relaxed) controls. Formally $V$ solves the coupled Hamilton–Jacobi–Bellman system

$$\max_{u\in\mathcal U}\Big[V'(x,\alpha)\big(b(x,\alpha) - u\big) + \tfrac12\sigma^2(x,\alpha)V''(x,\alpha) + \sum_{k}q_{\alpha k}V(x,k) + p(x,\alpha,u) - \delta V(x,\alpha)\Big] = 0,$$

which under regime switching has no closed-form solution.

**Assumptions.** $b(\cdot,\alpha)$ and $\sigma(\cdot,\alpha)$ are locally Lipschitz, the uncontrolled equation has a unique global solution from every $(x,\alpha)$, and $p(\cdot,\alpha,\cdot)$ is bounded and continuous.

**Theorem.** Let $\{(X^h_n, \alpha^h_n)\}$ be a controlled Markov chain on a grid of mesh $h$ with interpolation intervals $\Delta t^h(x,k,u)$ and value function $V^h$, and suppose the chain is locally consistent with the controlled switching diffusion in the sense of the source (Appendix A, local consistency conditions): writing $\Delta X^h_n = X^h_{n+1} - X^h_n$ and conditioning on the past with $X^h_n = x$, $\alpha^h_n = k$, $U^h_n = u$,

$$\begin{aligned}
\mathbb E\,\Delta X^h_n &= \big(b(x,k) - u\big)\Delta t^h + o(\Delta t^h), \qquad \mathrm{Var}\,\Delta X^h_n = \sigma^2(x,k)\Delta t^h + o(\Delta t^h),\\
\mathbb P(\alpha^h_{n+1} = l) &= q_{kl}\Delta t^h + o(\Delta t^h)\ \ (l \ne k), \qquad \mathbb P(\alpha^h_{n+1} = k) = 1 + q_{kk}\Delta t^h + o(\Delta t^h),\\
&\sup_{n,\omega}|\Delta X^h_n| \to 0 \quad (h \to 0).
\end{aligned}$$

Then for every $(x,\alpha) \in \mathbb R_+ \times \mathcal M$,

$$V^h(x, \alpha) \to V(x, \alpha) \qquad (h \to 0),$$

so a near-optimal harvesting–stocking policy of the chain is near-optimal for the diffusion. The switching and jump-size conditions cannot be dropped: a chain that never changes regime matches the mean and variance conditions, and its values converge to those of the problem with the environment frozen, not to $V$. The same convergence holds in two extensions:

- *Uncertain price.* The per-unit price is $p_0(x, \alpha, u) + \Phi(t)$, where $d\Phi(t) = b_0(\Phi(t), \alpha(t))\,dt + \sigma_0(\Phi(t), \alpha(t))\,dw_0(t)$, $\Phi(0) = \varphi \ge 0$, with $w_0$ a Brownian motion independent of $W$; the revenue rate is $\big(p_0(X, \alpha, U) + \Phi\big)U$, as in (3.3) of the source. If the assumptions above hold, $b_0(\cdot, \alpha)$ and $\sigma_0(\cdot, \alpha)$ are locally Lipschitz, and the price equation has a unique solution with $\Phi(t) \ge 0$ and $\sup_{t\ge0}E|\Phi(t)| < \infty$, then the value functions of chains on $(\Phi, X, \alpha)$ that are locally consistent in the sense of the source's Appendix A, uncertain-price subsection (the conditions above, the analogous mean and variance conditions for $\Delta\Phi^h_n$ with $b_0$ and $\sigma_0^2$, and $\sup_{n,\omega}(|\Delta X^h_n| + |\Delta\Phi^h_n|) \to 0$) converge to the value function $\hat V(\varphi, x, \alpha)$.
- *Seasonality.* If $b(t, x, \alpha)$, $\sigma(t, x, \alpha)$ and $p(t, x, \alpha, u)$ are locally Lipschitz (for $b, \sigma$), bounded and continuous (for $p$), periodic in $t$ with period $T > 0$, and the uncontrolled system has a unique global solution from every $(\gamma, x, \alpha) \in [0, T) \times \mathbb R_+ \times \mathcal M$, then the value functions of chains on $(\gamma, X, \alpha)$ that are locally consistent in the sense of the source's Appendix A, seasonality subsection (the conditions above with the time-dependent coefficients, the phase advancing by $\Delta t^h$ modulo $T$, and vanishing increments) converge for every such initial state.

## Proof sketch

This is the Kushner–Dupuis Markov chain approximation method. Local consistency makes the piecewise-constant interpolations of the chain, together with relaxed controls, tight; every weak limit is a solution of the controlled switching diffusion under some relaxed control, and the interpolated switching process converges weakly to the Markov chain with generator $Q$. Upper and lower bounds then follow: $\limsup_h V^h \le V$ because limits of chain-optimal controls are admissible for the diffusion, and $\liminf_h V^h \ge V$ by approximating any $\varepsilon$-optimal diffusion control by piecewise-constant controls realizable on the chain. Numerically, the method shows how random switching and seasonality shift the optimal policy between harvesting and stocking regimes.

## Sources

- Alexandru Hening, Ky Quan Tran and Sergiu C. Ungureanu, "The effects of random and seasonal environmental fluctuations on optimal harvesting and stocking", *Journal of Mathematical Biology* 84 (2022), 41, <https://doi.org/10.1007/s00285-022-01750-2>. Preprint version: arXiv:2109.13169 (2021), standing assumptions, HJB equation, local consistency lemma, Theorem 2.4 (regime switching), Theorem 3.1 (uncertain price, Section 3.2) and Theorem 3.2 (seasonality, Section 3.3), <https://doi.org/10.48550/arXiv.2109.13169>.
