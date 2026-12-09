# Generalized gamma limit of the k-th fastest first passage time

This page considers $N$ independent diffusive searchers, where one searcher's chance of having arrived grows like a power of time at short times. It asks how the rescaled arrival time of the $k$-th fastest searcher is distributed as the number of searchers grows.

**Setting.** Let $\tau_1, \tau_2, \dots$ be i.i.d. first passage times of independent diffusive searchers to a target. For $1 \le k \le N$, let $T_{k,N}$ be the $k$-th smallest of $\tau_1, \dots, \tau_N$. For functions $f, g$, $f(t) \sim g(t)$ means $f(t)/g(t) \to 1$. $\Gamma$ is the gamma function, $\Gamma(z) = \int_0^\infty u^{z-1}e^{-u}\,du$. For $p > 0$ and an integer $k \ge 1$, $\mathrm{gen}\Gamma(1, p, k)$ is the law of a random variable $Y > 0$ with probability density $\frac{p}{\Gamma(k)} s^{kp-1} e^{-s^p}$ for $s > 0$.

**Theorem.** Suppose that for some $A > 0$ and $p > 0$

$$\mathbb P(\tau_1 \le t) \sim A t^p \qquad (t \to 0^+).$$

Then, for each fixed $k \ge 1$, $(AN)^{1/p}T_{k,N}$ converges to a generalized gamma law $\mathrm{gen}\Gamma(1, p, k)$ in distribution as $N \to \infty$.

## Proof sketch

At the scale $t = s(AN)^{-1/p}$ one has $\mathbb P(\tau_1 \le t) = (s^p/N)(1 + o(1))$. The $k$-th order statistic then follows from the Poisson approximation of the number of $\tau_n \le t$.

## Sources

- Jacob B. Madrid and Sean D. Lawley, "Competition between slow and fast regimes for extreme first passage times of diffusion *", *Journal of Physics A: Mathematical and Theoretical* 53 (2020), 335002, <https://doi.org/10.1088/1751-8121/ab96ed>. Preprint version: arXiv:2004.05414 (2020), Section 3, <https://doi.org/10.48550/arXiv.2004.05414>.
