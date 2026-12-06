# Convergence of probability-flow ODE samplers with Langevin correctors

Pairing deterministic probability-flow ODE steps with underdamped Langevin corrector steps achieves TV accuracy $\varepsilon$ in $\tilde{O}(L^2 \sqrt{d} / \varepsilon)$ score evaluations, improving dimension and accuracy scaling over pure DDPM.

Let $d \ge 1$, let $q$ be a smooth data distribution on $\mathbb{R}^d$ with finite second moment $m_2^2$ whose intermediate forward OU scores $\nabla \log q_t$ are $L$-Lipschitz ($L \ge 1$) for all $t \in [0, T]$, and let $s_t$ be an $L^2$-accurate score estimate with error $\varepsilon_{\mathrm{score}}$.

Pure deterministic probability-flow ODE discretization lacks diffusive noise to contract local discretization errors in KL or TV without score-Jacobian bounds; interleaving probability-flow ODE predictor steps with Langevin MCMC corrector steps targeting $q_t$ restores non-log-concave convergence (Chen, Chewi, Lee, Li, Lu, and Salim, NeurIPS 2023):

1. **Underdamped Langevin corrector (DPUM, Theorem 3).** Pairing exponential-integrator probability-flow ODE predictor steps with underdamped Langevin Monte Carlo corrector steps outputs a sample within $\mathrm{TV}(q_\delta, \hat{p}) \le \varepsilon$ (provided $\varepsilon_{\mathrm{score}} = \tilde{O}(\varepsilon / \sqrt{L})$) using

    $$
    N = \tilde{O}\!\left(\frac{L^2 \sqrt{d}}{\varepsilon}\right)
    $$

    score evaluations, improving both the dimension dependence from $d$ to $\sqrt{d}$ and the accuracy dependence from $1/\varepsilon^2$ to $1/\varepsilon$ relative to DDPM.

2. **Overdamped Langevin corrector (DPOM, Theorem 2).** Using an overdamped Langevin corrector instead achieves $\mathrm{TV}(q_\delta, \hat{p}) \le \varepsilon$ in $\tilde{O}(L^3 d / \varepsilon^2)$ score evaluations.

## Depends on

- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)
- [Girsanov KL error bound for continuous reverse-time diffusion](girsanov-kl-error-of-continuous-reverse-diffusion.md)

## Proof depends on

- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)
- [Girsanov KL error bound for continuous reverse-time diffusion](girsanov-kl-error-of-continuous-reverse-diffusion.md)

## Expansion

A complete expansion formalizes the predictor–corrector analysis of Chen et al. (2023):

1. **Short-time $W_2$ discretization error of the exponential-integrator probability-flow ODE.** Bound the one-step $W_2$ discrepancy of the deterministic ODE update on $[t_k, t_{k+1}]$ under $L$-Lipschitz scores.
2. **Regularizing effect of underdamped and overdamped Langevin correctors.** Prove that running a short Langevin corrector targeting $q_{t_k}$ converts $W_2$ predictor error into KL/TV error at cost $O(W_2^2 / \eta_{\mathrm{corr}})$ without log-concavity, via short-time Harnack / reverse-regularization estimates.
3. **Iteration budget.** Balance predictor step size and corrector steps to obtain $\tilde{O}(L^2 \sqrt{d} / \varepsilon)$ for DPUM (Theorem 3) and $\tilde{O}(L^3 d / \varepsilon^2)$ for DPOM (Theorem 2).

## Sources

- S. Chen, S. Chewi, H. Lee, Y. Li, J. Lu, and A. Salim, *The probability flow ODE is provably fast*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), Theorems 2 and 3. <https://proceedings.neurips.cc/paper_files/paper/2023/hash/d84a27ff694345aacc21c72097a69ea2-Abstract-Conference.html>
