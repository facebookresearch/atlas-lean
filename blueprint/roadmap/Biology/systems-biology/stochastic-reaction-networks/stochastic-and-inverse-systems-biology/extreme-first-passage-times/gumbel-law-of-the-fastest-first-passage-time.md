# Gumbel law of the fastest first passage time

This page considers $N$ independent diffusive searchers, where one searcher's chance of having arrived is exponentially small at short times, as when the searchers start at a positive distance from the target. It asks how the arrival time of the fastest searcher is distributed as the number of searchers grows.

**Setting.** Let $\tau_1, \tau_2, \dots$ be i.i.d. nonnegative first passage times of independent diffusive searchers to a target. For $N \ge 1$, let $T_N = \min\{\tau_1, \dots, \tau_N\}$ be the **extreme first passage time**. For functions $f, g$, $f(t) \sim g(t)$ means $f(t)/g(t) \to 1$. The *Gaussian short-time case* means that $\mathbb P(\tau_1 \le t) \sim At^pe^{-C/t}$ as $t \to 0^+$ for some constants $C > 0$, $A > 0$ and $p \in \mathbb R$. Here $\ln$ is the natural logarithm. For $N \ge 2$, the scaling $a_N$ is the number $a_N = C/(\ln N)^2$. For $N \ge 2$, the centering $b_N$ is the number

$$b_N = \frac{C}{\ln N} + \frac{Cp\ln(\ln N)}{(\ln N)^2} - \frac{C\ln(AC^p)}{(\ln N)^2}.$$

$\mathrm{Gumbel}(0, 1)$ is the law of a random variable $X$ with $\mathbb P(X \le x) = 1 - \exp(-e^{x})$ for $x \in \mathbb R$.

**Theorem.** In the Gaussian short-time case $\mathbb P(\tau_1 \le t) \sim At^pe^{-C/t}$ the fastest time obeys a Gumbel law: $(T_N - b_N)/a_N \to \mathrm{Gumbel}(0, 1)$ in distribution as $N \to \infty$, with $a_N$ and $b_N$ as defined above.

## Sources

- Jacob B. Madrid and Sean D. Lawley, "Competition between slow and fast regimes for extreme first passage times of diffusion *", *Journal of Physics A: Mathematical and Theoretical* 53 (2020), 335002, <https://doi.org/10.1088/1751-8121/ab96ed>. Preprint version: arXiv:2004.05414 (2020), Section 3, <https://doi.org/10.48550/arXiv.2004.05414>.
