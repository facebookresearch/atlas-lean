# Finite-time blow-up of excitatory noisy integrate-and-fire networks

**Setting.** Let $V_R < V_F$ be the reset and threshold potentials of the nonlinear noisy leaky integrate-and-fire (NNLIF) population model, $h(v, n)$ its drift and $a(n)$ its diffusion coefficient, and $p^0$ an initial density on $(-\infty, V_F)$ that is nonnegative almost everywhere and integrable, with $\int_{-\infty}^{V_F} p^0 = 1$. A [global weak solution](is-global-weak-solution.md) is a pair $(p, N)$ such that $p(t, \cdot) \ge 0$ almost everywhere on $(-\infty, V_F)$ for every $t \ge 0$, $p$ has an $L^\infty([0, \infty); L^1(-\infty, V_F))$ representative, the firing rate $N$ is nonnegative almost everywhere and locally integrable on $[0, \infty)$, and, for every $T > 0$ and every [admissible test](is-admissible-test.md) $\varphi$ (smooth on $(-\infty, V_F] \times [0, T]$, with $\varphi$, $\partial_t \varphi$, $\partial_v^2 \varphi$ and $v\,\partial_v \varphi$ bounded on $(-\infty, V_F) \times (0, T)$), all the integrands below are integrable and

$$\int_0^T \!\! \int_{-\infty}^{V_F} p \,\big[-\partial_t \varphi - h(v, N(t))\,\partial_v \varphi - a(N(t))\,\partial_v^2 \varphi\big] \,dv\,dt = \int_0^T N(t)\,\big[\varphi(V_R, t) - \varphi(V_F, t)\big]\,dt + \int_{-\infty}^{V_F} p^0(v)\,\varphi(v, 0)\,dv - \int_{-\infty}^{V_F} p(T, v)\,\varphi(v, T)\,dv.$$

**Theorem.** Let $b > 0$ and $a_m > 0$, and assume $h(v, n) + v \ge b n$ for $v \le V_F$ and $n \ge 0$, and $a(n) \ge a_m$ for $n \ge 0$. Let $\mu > \max(V_F / a_m, 1/b)$. If

$$\int_{-\infty}^{V_F} e^{\mu v}\,p^0(v)\,dv \;\ge\; \frac{e^{\mu V_F} - e^{\mu V_R}}{b \mu},$$

then there is no global weak solution.

## Sources

- María J. Cáceres, José A. Carrillo and Benoît Perthame, "Analysis of Nonlinear Noisy Integrate&Fire Neuron Models: blow-up and steady states", *The Journal of Mathematical Neuroscience* 1 (2011), 7, <https://doi.org/10.1186/2190-8567-1-7>. Preprint version: arXiv:1010.4683 (2010), model and coefficient assumptions (Section 1), Definition 2.1 and Theorem 2.2 (Section 2), <https://doi.org/10.48550/arXiv.1010.4683>.
