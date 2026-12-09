# Logarithmic decay of the mean fastest first passage time

This page considers $N$ independent diffusive searchers, where one searcher's chance of having arrived is exponentially small at short times. It asks how the mean arrival time of the fastest searcher decreases as the number of searchers grows.

**Setting.** Let $\tau_1, \tau_2, \dots$ be i.i.d. nonnegative first passage times of independent diffusive searchers to a target. For $N \ge 1$, let $T_N = \min\{\tau_1, \dots, \tau_N\}$ be the **extreme first passage time**. For functions $f, g$, $f \sim g$ means $f/g \to 1$ in the stated limit. The *Gaussian short-time case* means that $\mathbb P(\tau_1 \le t) \sim At^pe^{-C/t}$ as $t \to 0^+$ for some constants $C > 0$, $A > 0$ and $p \in \mathbb R$. Here $\ln$ is the natural logarithm.

**Theorem.** In the Gaussian short-time case, if $\mathbb E[T_N] < \infty$ for some $N$, then $\mathbb E[T_N] \sim C/\ln N$ as $N \to \infty$.

Without that hypothesis the mean can be infinite for every $N$. This happens for escape to a ball in three dimensions, where a searcher never hits with positive probability.

## Sources

- Jacob B. Madrid and Sean D. Lawley, "Competition between slow and fast regimes for extreme first passage times of diffusion *", *Journal of Physics A: Mathematical and Theoretical* 53 (2020), 335002, <https://doi.org/10.1088/1751-8121/ab96ed>. Preprint version: arXiv:2004.05414 (2020), Section 3, <https://doi.org/10.48550/arXiv.2004.05414>.
