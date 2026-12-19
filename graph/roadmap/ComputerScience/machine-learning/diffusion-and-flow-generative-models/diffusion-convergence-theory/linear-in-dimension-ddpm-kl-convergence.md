# Linear-in-dimension KL convergence of discretized DDPM

For a data distribution $q$ with identity covariance and no score-Lipschitz assumption, discretized DDPM with a uniform-then-exponentially-shrinking step schedule achieves $\mathrm{KL}(q_\delta \| \hat{p}_{T-\delta}) \le \varepsilon^2$ in $\tilde{O}(d \log^2(1/\delta)/\varepsilon^2)$ steps.

Let $d \ge 1$, let $q \in \mathcal{P}_2(\mathbb{R}^d)$ be a data distribution with finite second moments and $\mathrm{Cov}(q) = I_d$ (Benton et al., Assumption 2; no smoothness, log-concavity, or global score-Lipschitz assumption), let $T \ge 1$, and let $\delta \in (0, 1)$ be an early-stopping time.

Run the exponential-integrator DDPM discretization of the reverse-time OU SDE over $N$ time steps $0 = t_0 < t_1 < \dots < t_N = T - \delta$ using a **uniform-then-exponentially-shrinking** step-size schedule satisfying $\gamma_k = t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ (constant steps for $T - t \ge 1$, then shrinking proportionally to $T - t$ near $T - \delta$) and an approximate score $s$ with weighted $L^2$ error

$$
\sum_{k=0}^{N-1} \gamma_k \, \mathbb{E}_{X \sim q_{T - t_k}}\Bigl[\bigl\|s_{T - t_k}(X) - \nabla \log q_{T - t_k}(X)\bigr\|_2^2\Bigr] \le \varepsilon_{\mathrm{score}}^2.
$$

Then the terminal output distribution $\hat{p}_{T - \delta}$ satisfies (Benton, De Bortoli, Doucet, and Deligiannidis, Theorem 1), up to a universal constant $C > 0$:

$$
\mathrm{KL}\bigl(q_\delta \,\|\, \hat{p}_{T - \delta}\bigr) \le C \bigl( \varepsilon_{\mathrm{score}}^2 + \kappa^2 \, d \, N + \kappa \, d \, T + d \, e^{-2T} \bigr).
$$

By Corollary 1, for $N \ge \log(1/\delta)$ there are times $0 = t_0 < \dots < t_N = T - \delta$ satisfying the step condition with $\kappa = \Theta\bigl((T + \log(1/\delta))/N\bigr)$; taking $T = \tfrac{1}{2} \log(d / \varepsilon_{\mathrm{score}}^2)$ and $N = \Theta\bigl(d (T + \log(1/\delta))^2 / \varepsilon_{\mathrm{score}}^2\bigr)$ gives $\mathrm{KL}(q_\delta \| \hat{p}_{T - \delta}) = O(\varepsilon_{\mathrm{score}}^2)$, so $\tilde{O}(d \log^2(1/\delta) / \varepsilon^2)$ steps approximate $q_\delta$ to within $\varepsilon^2$ in KL divergence — **linear in dimension $d$**.

For a general covariance, Benton et al. (Appendix C, Theorem 2) add a discretization term proportional to $\kappa$ times the second moment of $q$; that version is not stated here.

## Depends on

- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)

## Proof depends on

- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)

## Related topics

- [Girsanov KL error bound for continuous reverse-time diffusion](reverse-ou-kl-bound.md): the continuous-time comparison with a full-horizon reverse SDE and a Lipschitz score field, which this result does not reduce to directly.

## Expansion

A complete expansion formalizes the stochastic-localization argument of Benton et al. (2024):

1. **Exact second-moment representation of the score difference.** Write $\nabla \log q_{T-t}(X_t)$ via Tweedie's formula as a conditional expectation of the clean sample $X_0$ along the reverse filtration.
2. **Martingale covariance bound along the reverse OU path (Lemma 3).** Track the trace of the conditional covariance $\Sigma_t = \operatorname{Cov}(X_0 \mid \bar{X}_t)$ via Itô's formula, proving that $\int \operatorname{tr}(\Sigma_t)\, dt$ scales linearly with $d$ without any Lipschitz assumption on $\nabla \log q_t$.
3. **Discretization error summation over the uniform-then-exponentially-shrinking grid.** Combine the per-step Girsanov error (a path-space comparison with the score evaluated at grid points, for possibly singular data and early stopping, which needs its own page) with the covariance integral to obtain the $O(d \log^2(1/\delta) / \varepsilon^2)$ iteration complexity.

## Sources

- J. Benton, V. De Bortoli, A. Doucet, and G. Deligiannidis, *Nearly $d$-linear convergence bounds for diffusion models via stochastic localization*, Twelfth International Conference on Learning Representations (ICLR 2024), Theorem 1 and Corollary 1. <https://openreview.net/forum?id=r5njV3BsuD>
