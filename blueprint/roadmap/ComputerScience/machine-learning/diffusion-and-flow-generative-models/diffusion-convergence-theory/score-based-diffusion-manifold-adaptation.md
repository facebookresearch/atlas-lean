# Wasserstein convergence of diffusion models under the manifold hypothesis

When data lie on a compact lower-dimensional submanifold $\mathcal{M} \subset \mathbb{R}^d$, score-based diffusion converges in $W_1$ with error governed by diameter and early stopping while avoiding the ambient density blow-up as $t \downarrow 0$.

Let $\mathcal{M} \subset \mathbb{R}^d$ be a compact smooth submanifold of intrinsic dimension $d_0 < d$ with diameter $D = \operatorname{diam}(\mathcal{M}) < \infty$ and radius $R = \sup_{y \in \mathcal{M}} \|y\|_2 < \infty$ (more generally, any compact subset of $\mathbb{R}^d$ with diameter $D$ and radius $R$ for the early-stopping bound), and let $q$ be a probability measure supported on $\mathcal{M}$.

1. **Failure of TV and score blow-up as $t \downarrow 0$.** When $q$ is supported on a lower-dimensional submanifold ($d_0 < d$), $q$ is singular with respect to $d$-dimensional Lebesgue measure, so any absolutely continuous sampler output $\hat{p}$ has $\mathrm{TV}(q, \hat{p}) = 1$. Along the forward OU diffusion, the score norm obeys $\|\nabla \log q_t(x)\|_2 \le (\|x\|_2 + R) / \sigma_t^2 = O(1 / t)$, its normal-direction curvature scales as $O(1 / t)$, and its spatial Lipschitz constant blows up as $O(D^2 / t^2 + 1 / t)$ as $t \downarrow 0$ (since the posterior covariance is bounded in terms of $D^2$).
2. **Quantitative $W_1$ convergence with early stopping (De Bortoli, Theorem 1).** Stopping the reverse diffusion at $t = \delta > 0$ and controlling the score approximation error $\varepsilon_{\mathrm{score}}$ in $L^\infty$ (or weighted $L^2$) yields an explicit $W_1(q, \hat{p}_{T - \delta})$ error bound decomposing into:
   - the early-stopping smoothing error $W_1(q, q_\delta) \le W_2(q, q_\delta) = O(\sqrt{\delta (d + R^2)})$,
   - the exponential mixing error $O(e^{-T} (R + \sqrt{d}))$, and
   - the score and discretization errors over $[\delta, T]$,

   proving that score-based diffusion models converge in Wasserstein distance under the manifold hypothesis without requiring $q$ to admit a Lebesgue density.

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
- [Girsanov KL error bound for continuous reverse-time diffusion](girsanov-kl-error-of-continuous-reverse-diffusion.md)

## Expansion

A complete expansion formalizes the manifold-hypothesis analysis of De Bortoli (2022):

1. **Exact score and Hessian blow-up bounds on compact support.** Derive $\|\nabla \log q_t(x)\|_2 \le (\|x\|_2 + R) / (1 - e^{-2t})$ and the $O(D^2 / t^2 + 1 / t)$ score-Lipschitz bound from the Gaussian posterior representation of $\nabla \log q_t$ and $\nabla^2 \log q_t$.
2. **Continuous-to-discrete $W_1$ coupling via reflection / synchronous coupling.** Bound $W_1(q_\delta, \hat{p}_{T - \delta})$ over the non-singular interval $[\delta, T]$ using the finite diameter $D$ and step sizes adapted near $\delta$.
3. **Optimization over early-stopping time $\delta$ (Theorem 1).** Combine $W_1(q, q_\delta)$ with the $[\delta, T]$ sampling error via the triangle inequality to obtain explicit $W_1$ accuracy rates as a function of $D$, $d$, and $\varepsilon_{\mathrm{score}}$.

## Sources

- V. De Bortoli, *Convergence of denoising diffusion models under the manifold hypothesis*, Transactions on Machine Learning Research (2022), Theorem 1 and Section 3. <https://openreview.net/forum?id=MhK5aXo3gB>
