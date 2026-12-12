# Continuum limit of the Gaussian SPRT to the two-boundary drift–diffusion model

In the small-step continuum limit of a sequential probability ratio test between two symmetric Gaussian sensory hypotheses, the discrete log-likelihood ratio converges to the two-boundary Wiener drift–diffusion decision process with zero boundary overshoot.

**Theorem.** Fix signal mean $\mu > 0$, noise standard deviation $\sigma > 0$, and log-likelihood thresholds $a < 0 < b$. For step size $\Delta t > 0$, observe i.i.d. sensory increments $\Delta X_k \sim \mathcal{N}(+\mu\Delta t, \sigma^2\Delta t)$ under $H_1$ and $\Delta X_k \sim \mathcal{N}(-\mu\Delta t, \sigma^2\Delta t)$ under $H_0$.

1. At every $\Delta t > 0$, the exact single-step log-likelihood ratio is

    $$
    \Delta \Lambda_k = \ln\frac{p_1(\Delta X_k)}{p_0(\Delta X_k)} = \frac{2\mu}{\sigma^2}\,\Delta X_k,
    $$

    whose cumulative sum $\Lambda_{\lfloor t/\Delta t\rfloor}$ has mean $\pm \frac{2\mu^2}{\sigma^2}\lfloor t/\Delta t\rfloor\Delta t$ under $H_1$ ($+$) and $H_0$ ($-$) and variance $\frac{4\mu^2}{\sigma^2}\lfloor t/\Delta t\rfloor\Delta t$.

2. As $\Delta t \to 0^+$, the continuous-time interpolated log-likelihood process converges, as random functions on $[0, T]$ for each $T > 0$ and in the sense of distributions, to the Wiener diffusion $Y_t = \pm v_{\Lambda} t + s_{\Lambda} W_t$ on $(a, b)$ started at $Y_0 = 0$ with drift $v_{\Lambda} = 2\mu^2/\sigma^2$ and diffusion scale $s_{\Lambda} = 2\mu/\sigma$ (equivalently, the shifted process $\tilde{Y}_t = Y_t - a$ evolves on $(0, b - a)$ from $z = -a$, and the rescaled evidence $X_t = \frac{\sigma^2}{2\mu} Y_t$ has drift $\pm\mu$, diffusion $\sigma$, and boundaries $(\frac{\sigma^2}{2\mu}a, \frac{\sigma^2}{2\mu}b)$).

**Derivation.** Computing the ratio of Gaussian densities cancels $\Delta X_k^2$ and $\mu^2\Delta t^2$, leaving $\Delta \Lambda_k = (2\mu/\sigma^2)\Delta X_k$. Because the Gaussian sum is already exactly normal at every dyadic grid point, Donsker's invariance principle (and exact Gaussian embedding) gives convergence of both the trajectory and the exit pair $(C, T)$ to the continuous Wiener first-exit problem, where continuous paths hit boundaries with zero overshoot. (In continuous time, the separate sequential Wiener optimality theorem of Peskir and Shiryaev, Ch. VI, §21, shows that constant thresholds $a < 0 < b$ simultaneously minimize $\mathbb{E}_0[T]$ and $\mathbb{E}_1[T]$ among all tests with finite mean stopping times and error probabilities at most $(\alpha, \beta)$.)

## Depends on

- [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md)
- [Two-boundary Wiener diffusion decision process](../../brain-and-cognitive-science/decisions/wiener-diffusion-decision-process.md)

## Proof depends on

- [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md)
- [Two-boundary Wiener diffusion decision process](../../brain-and-cognitive-science/decisions/wiener-diffusion-decision-process.md)

## Sources

- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision making: a formal analysis of models of performance in two-alternative forced-choice tasks," *Psychological Review* 113(4) (2006), 700–765, Appendix A, "The Continuum Limit of the SPRT", Eqs. (A17)–(A25). <https://doi.org/10.1037/0033-295X.113.4.700>
- M. Stone, "Models for choice-reaction time," *Psychometrika* 25(3) (1960), 251–260. <https://doi.org/10.1007/BF02289729>
- G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*, Birkhäuser, 2006, Ch. VI, §21. <https://doi.org/10.1007/978-3-7643-7390-0>
