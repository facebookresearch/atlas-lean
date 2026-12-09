# Moments of the k-th fastest first passage time

This page considers $N$ independent diffusive searchers, where one searcher's chance of having arrived grows like a power of time at short times. It asks how the moments of the $k$-th fastest arrival time behave as the number of searchers grows, including the mean arrival time of the fastest searcher.

**Setting.** Let $\tau_1, \tau_2, \dots$ be i.i.d. first passage times of independent diffusive searchers to a target. For $1 \le k \le N$, let $T_{k,N}$ be the $k$-th smallest of $\tau_1, \dots, \tau_N$, and let $T_N = T_{1,N}$ be the **extreme first passage time**. For functions $f, g$, $f \sim g$ means $f/g \to 1$ in the stated limit. $\Gamma$ is the gamma function, $\Gamma(z) = \int_0^\infty u^{z-1}e^{-u}\,du$.

**Theorem.** Suppose that for some $A > 0$ and $p > 0$

$$\mathbb P(\tau_1 \le t) \sim A t^p \qquad (t \to 0^+),$$

and fix $k \ge 1$. If $\mathbb E[T_N] < \infty$ for some $N$, then for every $m > 0$

$$\mathbb E[(T_{k,N})^m] \sim \frac{\Gamma(k + m/p)/\Gamma(k)}{(AN)^{m/p}} \qquad (N \to \infty),$$

and in particular $\mathbb E[T_N] \sim \Gamma(1 + 1/p)(AN)^{-1/p}$.

## Proof sketch

Moment convergence needs only finiteness of one moment, because the large-$N$ minimum lives where the short-time asymptotics applies.

## Sources

- Jacob B. Madrid and Sean D. Lawley, "Competition between slow and fast regimes for extreme first passage times of diffusion *", *Journal of Physics A: Mathematical and Theoretical* 53 (2020), 335002, <https://doi.org/10.1088/1751-8121/ab96ed>. Preprint version: arXiv:2004.05414 (2020), Section 3, <https://doi.org/10.48550/arXiv.2004.05414>.
