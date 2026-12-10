# Exponential order statistics under slow escape

Sometimes a single searcher's first passage time to a target becomes slow and nearly exponential as a small parameter vanishes, as in narrow escape or escape from a deep potential well. This page asks how the ordered arrival times of a fixed number $N$ of independent searchers are then distributed.

**Setting.** Let $\varepsilon > 0$ be a small parameter, such as the target size in the narrow escape problem or a parameter measuring the noise strength relative to the depth of a potential well. Let $\tau = \tau(\varepsilon) > 0$ be the first passage time of a single diffusive searcher to the target. Let $\tau_1, \dots, \tau_N$ be $N \ge 1$ independent realizations of $\tau$. For $k \in \{1, \dots, N\}$, let $T_{k,N}$ be the $k$-th smallest of $\tau_1, \dots, \tau_N$ (its $k$-th order statistic). Let $\lambda = \lambda(\varepsilon) > 0$ be a scaling. $\mathrm{Exp}(1)$ is the unit exponential law, the law of a random variable $X$ with $\mathbb P(X > x) = e^{-x}$ for $x \ge 0$; a unit exponential is a random variable with this law. The $k$-th order statistic of $N$ independent unit exponentials $Y_1, \dots, Y_N$ is the $k$-th smallest of $Y_1, \dots, Y_N$. Convergence $\to$ is convergence in distribution as $\varepsilon \to 0$.

**Proposition (slow-escape regime).** Suppose that $\lambda\tau \to \mathrm{Exp}(1)$ in distribution as the small parameter $\varepsilon \to 0$ (narrow escape, deep potential well). Then for fixed $N$ the order statistics satisfy $\lambda T_{k,N} \to$ the $k$-th order statistic of $N$ independent unit exponentials, for each $k \in \{1, \dots, N\}$, in distribution as $\varepsilon \to 0$.

## Sources

- Jacob B. Madrid and Sean D. Lawley, "Competition between slow and fast regimes for extreme first passage times of diffusion *", *Journal of Physics A: Mathematical and Theoretical* 53 (2020), 335002, <https://doi.org/10.1088/1751-8121/ab96ed>. Preprint version: arXiv:2004.05414 (2020), Proposition 1 (Section 2), <https://doi.org/10.48550/arXiv.2004.05414>.
