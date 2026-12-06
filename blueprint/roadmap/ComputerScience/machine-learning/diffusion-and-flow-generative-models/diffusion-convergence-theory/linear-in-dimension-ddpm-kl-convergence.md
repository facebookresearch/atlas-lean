# Linear-in-dimension KL convergence of discretized DDPM

With only a finite second-moment assumption on the data distribution $q$ and no score-Lipschitz assumption, discretized DDPM with a uniform-then-exponentially-shrinking step schedule achieves $\mathrm{KL}(q_\delta \| \hat{p}_{T-\delta}) \le \varepsilon^2$ in $\tilde{O}(d/\varepsilon^2)$ steps.

Let $d \ge 1$, let $q \in \mathcal{P}_2(\mathbb{R}^d)$ be **any** data distribution with finite second moment $m_2^2 = \mathbb{E}_{X \sim q}[\|X\|_2^2] < \infty$ (with no smoothness, log-concavity, or global score-Lipschitz assumption), let $T \ge 1$, and let $\delta \in (0, 1)$ be an early-stopping time.

Run the exponential-integrator DDPM discretization of the reverse-time OU SDE over $N$ time steps $0 = t_0 < t_1 < \dots < t_N = T - \delta$ using a **uniform-then-exponentially-shrinking** step-size schedule satisfying $\gamma_k = t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ (constant steps for $T - t \ge 1$, then shrinking proportionally to $T - t$ near $T - \delta$) and an approximate score $s$ with weighted $L^2$ error

$$
\sum_{k=0}^{N-1} \gamma_k \, \mathbb{E}_{X \sim q_{T - t_k}}\Bigl[\bigl\|s_{T - t_k}(X) - \nabla \log q_{T - t_k}(X)\bigr\|_2^2\Bigr] \le \varepsilon_{\mathrm{score}}^2.
$$

Then the terminal output distribution $\hat{p}_{T - \delta}$ satisfies (Benton, De Bortoli, Doucet, and Deligiannidis, Theorem 1), up to a universal constant $C > 0$:

$$
\mathrm{KL}\bigl(q_\delta \,\|\, \hat{p}_{T - \delta}\bigr) \le C \Bigl( \varepsilon_{\mathrm{score}}^2 + \kappa \, d \bigl(T + \log(1/\delta)\bigr) + \kappa^2 \, d \, N + (d + m_2^2) e^{-2T} \Bigr).
$$

By Corollary 1, choosing $\kappa \asymp \varepsilon^2 / \bigl(d (T + \log(1/\delta))\bigr)$ yields discretization error $O(\varepsilon^2)$ using $N = \Theta\bigl(d (T + \log(1/\delta))^2 / \varepsilon^2\bigr)$ score evaluations — **linear in dimension $d$**.

## Depends on

- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)
- [Girsanov KL error bound for continuous reverse-time diffusion](girsanov-kl-error-of-continuous-reverse-diffusion.md)

## Proof depends on

- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)
- [Girsanov KL error bound for continuous reverse-time diffusion](girsanov-kl-error-of-continuous-reverse-diffusion.md)
- [Exponential TV and $W_2$ mixing of the OU process from KL decay](ou-kl-exponential-decay-and-talagrand-t2.md)

## Expansion

A complete expansion formalizes the stochastic-localization argument of Benton et al. (2024):

1. **Exact second-moment representation of the score difference.** Write $\nabla \log q_{T-t}(X_t)$ via Tweedie's formula as a conditional expectation of the clean sample $X_0$ along the reverse filtration.
2. **Martingale covariance bound along the reverse OU path (Lemma 3).** Track the trace of the conditional covariance $\Sigma_t = \operatorname{Cov}(X_0 \mid \bar{X}_t)$ via Itô's formula, proving that $\int \operatorname{tr}(\Sigma_t)\, dt$ scales linearly with $d$ without any Lipschitz assumption on $\nabla \log q_t$.
3. **Discretization error summation over the uniform-then-exponentially-shrinking grid.** Combine the per-step Girsanov error with the covariance integral to obtain the $O(d \log^2(1/\delta) / \varepsilon^2)$ iteration complexity.

## Sources

- J. Benton, V. De Bortoli, A. Doucet, and G. Deligiannidis, *Nearly $d$-linear convergence bounds for diffusion models via stochastic localization*, Twelfth International Conference on Learning Representations (ICLR 2024), Theorem 1 and Corollary 1. <https://openreview.net/forum?id=r5njV3BsuD>
