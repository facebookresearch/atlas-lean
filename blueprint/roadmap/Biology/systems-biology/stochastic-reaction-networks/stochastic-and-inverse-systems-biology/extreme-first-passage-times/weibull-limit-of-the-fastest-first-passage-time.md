# Weibull limit of the fastest first passage time

This page considers $N$ independent diffusive searchers looking for a target, where one searcher's chance of having arrived grows like a power of time at short times. It asks how the rescaled arrival time of the fastest searcher is distributed as the number of searchers grows.

**Setting.** Let $\tau_1, \tau_2, \dots$ be i.i.d. first passage times of independent diffusive searchers to a target. For $N \ge 1$, let $T_N = \min\{\tau_1, \dots, \tau_N\}$ be the **extreme first passage time** of $N$ searchers. For functions $f, g$, $f(t) \sim g(t)$ means $f(t)/g(t) \to 1$. For $p > 0$, $\mathrm{Weibull}(1, p)$ is the law of a random variable $Y \ge 0$ with survival function $\mathbb P(Y > s) = e^{-s^p}$ for $s \ge 0$.

**Theorem (power-law short-time regime).** Suppose that for some $A > 0$ and $p > 0$

$$\mathbb P(\tau_1 \le t) \sim A t^p \qquad (t \to 0^+).$$

Then $(AN)^{1/p}T_N \to \mathrm{Weibull}(1, p)$ in distribution as $N \to \infty$.

## Proof sketch

$\mathbb P(T_N > t) = (1 - \mathbb P(\tau_1 \le t))^N$. At the scale $t = s(AN)^{-1/p}$ one has $\mathbb P(\tau_1 \le t) = (s^p/N)(1 + o(1))$, and $(1 - (s^p/N)(1 + o(1)))^N \to e^{-s^p}$, the Weibull survival function.

## Sources

- Jacob B. Madrid and Sean D. Lawley, "Competition between slow and fast regimes for extreme first passage times of diffusion *", *Journal of Physics A: Mathematical and Theoretical* 53 (2020), 335002, <https://doi.org/10.1088/1751-8121/ab96ed>. Preprint version: arXiv:2004.05414 (2020), Theorem 2 (Section 3), <https://doi.org/10.48550/arXiv.2004.05414>.
