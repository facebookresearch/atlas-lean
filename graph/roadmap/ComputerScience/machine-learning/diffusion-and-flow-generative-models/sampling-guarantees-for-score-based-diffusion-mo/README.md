# Sampling guarantees for score-based diffusion models

The convergence guarantee of Chen et al. for score-based diffusion sampling: the forward Ornstein–Uhlenbeck process from the data distribution, the DDPM sampler with its step size and horizon, started at the standard Gaussian and driven by score estimates whose error is measured in $L^2$ under the forward marginals, and its bound in total variation. The bound assumes a finite moment of order $2 + \eta$ for some $\eta > 0$ (it depends only on the second moment), a Lipschitz score along the forward process and a finite KL divergence from the standard Gaussian, and no log-concavity or functional inequality; choosing $T$ and $h$ makes the iteration count polynomial in $d$, $L$, $m_2$ and $1/\varepsilon$. Without the Lipschitz assumption, stopping the sampler early gives guarantees for compactly supported data.

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Score of a density](log-density-score.md)
- [DDPM sampler step](ddpm-step.md)
- [DDPM sampler laws](ddpm-law.md)
- [DDPM output law](ddpm-output.md)
- [Forward process at time zero](ou-marginal-zero.md)
- [Stationarity of the standard Gaussian](ou-marginal-std-gaussian.md)
- [One-step DDPM run](ddpm-output-one.md)
- [Estimates the DDPM output depends on](ddpm-output-congr.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](kl-convergence-of-the-ornstein-uhlenbeck-process.md)
- [Path-space discretization error for DDPM](ddpm-path-space-discretization-error.md)
- [Sampling guarantee for score-based diffusion (DDPM)](tv-dist-ddpm-output-le.md)
- [Early-stopped forward marginal of compactly supported data](early-stopped-ou-marginal-target.md)
- [Early-stopped DDPM guarantee in total variation for compactly supported data](early-stopped-ddpm-total-variation-guarantee.md)
- [Bounded Lipschitz metric](bounded-lipschitz-metric.md)
- [Total variation and Wasserstein bounds on the bounded Lipschitz metric](bounded-lipschitz-metric-upper-bounds.md)
- [Early-stopped DDPM guarantee in the bounded Lipschitz metric](early-stopped-ddpm-bounded-lipschitz-guarantee.md)
- [Projection onto a ball does not increase the Wasserstein distance of order 2](projection-onto-a-ball-contracts-w2.md)
- [Early-stopped DDPM guarantee in Wasserstein distance after projection onto a ball](early-stopped-ddpm-projected-w2-guarantee.md)
