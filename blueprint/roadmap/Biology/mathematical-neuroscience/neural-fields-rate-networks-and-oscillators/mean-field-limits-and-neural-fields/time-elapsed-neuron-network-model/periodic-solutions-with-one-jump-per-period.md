# Periodic solutions with one jump per period

This page concerns the time-elapsed neuron model with strong excitatory coupling, where the refractory threshold reacts sharply to the network activity. It asks whether, for a specific threshold, the network can fire in sustained, synchronized rhythms.

**Model.** Let $n(s,t)$ be the probability density of neurons whose last discharge was $s$ time units ago. With a firing rate that switches on after a refractory threshold $\sigma(\cdot)$ depending on the network activity,

$$
\partial_t n + \partial_s n + \mathbf{1}_{\{s \ge \sigma(N(t))\}}\, n = 0, \qquad N(t) = n(0,t) = \int_{\sigma(N(t))}^\infty n(s,t)\,ds,
$$

where $N(t)$ is the total firing rate, $\mathbf{1}_{\{s \ge \sigma(N(t))\}}$ equals $1$ when $s \ge \sigma(N(t))$ and $0$ otherwise, and $\sigma' \le 0$ models excitatory coupling. For a periodic solution, time runs over all of $\mathbb{R}$, so no initial density is needed.

**Threshold.** For $\alpha > 0$ let

$$N^-(\alpha) = \frac{1}{2e^\alpha - 1} < N^+(\alpha) = \frac{e^\alpha}{2e^\alpha - 1} < 1,$$

and take the Lipschitz continuous threshold

$$\sigma_\alpha(x) = \begin{cases} 2\alpha, & 0 \le x \le N^-(\alpha),\\ 2\alpha - \ln x + \ln N^-(\alpha), & N^-(\alpha) \le x \le N^+(\alpha),\\ \alpha, & x \ge N^+(\alpha).\end{cases}$$

This threshold takes values in $[\alpha, 2\alpha]$ (so it leaves $(0,1)$ when $\alpha > 1/2$) and has $\sup|\sigma_\alpha'| = 2e^\alpha - 1 > 1$ on $[N^-(\alpha), N^+(\alpha)]$, so the weak-coupling hypothesis $0 \le -\sigma'(x) \le m < 1$ fails.

**Theorem.** With $\sigma = \sigma_\alpha$, the $\alpha$-periodic function $N(t) = N^+(\alpha)e^{-t}$ on $(0,\alpha)$, which jumps from $N^-(\alpha)$ to $N^+(\alpha)$ once per period, together with the solution of the linear transport equation $\partial_t n + \partial_s n + \mathbf 1_{\{s \ge \sigma_\alpha(N(t))\}}n = 0$, $n(0,t) = N(t)$, obtained by characteristics, solves the model: $\int_{\sigma_\alpha(N(t))}^\infty n(s,t)\,ds = N(t)$ and $\int_0^\infty n(s,t)\,ds = 1$ for all $t$.

## Sources

- Khashayar Pakdaman, Benoît Perthame and Delphine Salort, "Relaxation and Self-Sustained Oscillations in the Time Elapsed Neuron Network Model", *SIAM Journal on Applied Mathematics* 73 (2013), 1260–1279, <https://doi.org/10.1137/110847962>. Preprint version: arXiv:1109.3014 (2011), Theorem 3, <https://doi.org/10.48550/arXiv.1109.3014>.
