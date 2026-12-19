# Wasserstein convergence of diffusion models under the manifold hypothesis

When data lie on a compact lower-dimensional submanifold $\mathcal{M} \subset \mathbb{R}^d$, score-based diffusion converges in $W_1$, with an error bound exponential in the reciprocal early-stopping time while avoiding the ambient density blow-up as $t \downarrow 0$.

Let $\mathcal{M} \subset \mathbb{R}^d$ be a compact smooth submanifold of intrinsic dimension $d_0 < d$ with diameter $D = \operatorname{diam}(\mathcal{M}) < \infty$ and radius $R = \sup_{y \in \mathcal{M}} \|y\|_2 < \infty$ (more generally, any compact subset of $\mathbb{R}^d$ with diameter $D$ and radius $R$ for the early-stopping bound), and let $q$ be a probability measure supported on $\mathcal{M}$.

1. **Failure of TV and score blow-up as $t \downarrow 0$.** When $q$ is supported on a lower-dimensional submanifold ($d_0 < d$), $q$ is singular with respect to $d$-dimensional Lebesgue measure, so any absolutely continuous sampler output $\hat{p}$ has $\mathrm{TV}(q, \hat{p}) = 1$. Along the forward OU diffusion, the score norm obeys $\|\nabla \log q_t(x)\|_2 \le (\|x\|_2 + R) / \sigma_t^2 = O(1 / t)$, and its spatial Lipschitz constant blows up as $O(D^2 / t^2 + 1 / t)$ as $t \downarrow 0$ (since the posterior covariance is bounded in terms of $D^2$).
2. **Quantitative $W_1$ convergence with early stopping (De Bortoli, Theorem 1).** Assume, as De Bortoli does: (A1) $q$ is supported on a compact set $\mathcal{M}$ with $0 \in \mathcal{M}$; (A2) the schedule $t \mapsto \beta_t$ of the forward process $dX_t = -\beta_t X_t\,dt + \sqrt{2\beta_t}\,dB_t$ is continuous and non-decreasing with $1/\bar{\beta} \le \beta_t \le \bar{\beta}$ on $[0, T]$, so that $\sigma_t^2 = 1 - \exp(-2\int_0^t \beta_s\,ds)$; (A3) the score approximation $s \in C([0, T] \times \mathbb{R}^d, \mathbb{R}^d)$ satisfies the weighted pointwise bound $\|s(t, x) - \nabla \log q_t(x)\| \le M (1 + \|x\|) / \sigma_t^2$ for all $t$ and $x$; and (A4) the step sizes satisfy $\gamma_k \sup_{v \in [T - t_{k+1}, T - t_k]} \beta_v / \sigma_v^2 \le \delta \le 1/2$ for $k < K$. If $T \ge 2\bar{\beta}(1 + \log(1 + D))$, the final step is $\gamma_K = \varepsilon$ (the early-stopping time), and $\varepsilon, M, \delta \le 1/32$, then the output $Y_K$ of the discretized backward process satisfies

    $$
    W_1(\mathcal{L}(Y_K), q) \le D_0 \Bigl( e^{\kappa/\varepsilon} (M + \delta^{1/2}) / \varepsilon^2 + e^{\kappa/\varepsilon} e^{-T/\bar{\beta}} + \varepsilon^{1/2} \Bigr),
    $$

    with $\kappa = D^2 (1 + \bar{\beta})/2$ and $D_0 = C (1 + \bar{\beta})^7 (1 + d + D^4)(1 + \log(1 + D))$ for a numerical constant $C$. The initialization and score terms are multiplied by $e^{\kappa/\varepsilon}$, exponential in the reciprocal stopping time; De Bortoli conjectures that additional assumptions on $\mathcal{M}$ improve this to polynomial dependence, and his Theorem 3 assumes a Hessian bound to obtain it.

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Early-stopped sampling guarantees for compactly supported data](../sampling-guarantees-for-score-based-diffusion-mo/early-stopped-sampling-for-compactly-supported-data.md)
- [Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup](ou-forward-wasserstein-exponential-contraction.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Early-stopped sampling guarantees for compactly supported data](../sampling-guarantees-for-score-based-diffusion-mo/early-stopped-sampling-for-compactly-supported-data.md)
- [Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup](ou-forward-wasserstein-exponential-contraction.md)

## Related topics

- [Girsanov KL error bound for continuous reverse-time diffusion](reverse-ou-kl-bound.md): the continuous-time comparison with a full-horizon reverse SDE and a Lipschitz score field, which this result does not reduce to directly.

## Expansion

A complete expansion formalizes the manifold-hypothesis analysis of De Bortoli (2022):

1. **Exact score and Hessian blow-up bounds on compact support.** Derive $\|\nabla \log q_t(x)\|_2 \le (\|x\|_2 + R) / (1 - e^{-2t})$ and the $O(D^2 / t^2 + 1 / t)$ score-Lipschitz bound from the Gaussian posterior representation of $\nabla \log q_t$ and $\nabla^2 \log q_t$.
2. **Continuous-to-discrete $W_1$ coupling via reflection / synchronous coupling.** Bound $W_1(q_\delta, \hat{p}_{T - \delta})$ over the non-singular interval $[\delta, T]$ using the finite diameter $D$ and step sizes adapted near $\delta$.
3. **Optimization over early-stopping time $\delta$ (Theorem 1).** Combine $W_1(q, q_\delta)$ with the $[\delta, T]$ sampling error via the triangle inequality to obtain explicit $W_1$ accuracy rates as a function of $D$, $d$, and $\varepsilon_{\mathrm{score}}$.

## Sources

- V. De Bortoli, *Convergence of denoising diffusion models under the manifold hypothesis*, Transactions on Machine Learning Research (2022), Theorem 1 and Section 3. <https://openreview.net/forum?id=MhK5aXo3gB>
