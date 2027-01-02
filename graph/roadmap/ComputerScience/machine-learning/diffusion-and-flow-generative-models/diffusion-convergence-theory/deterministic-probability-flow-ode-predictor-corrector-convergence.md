# Convergence of probability-flow ODE samplers with Langevin correctors

Pairing deterministic probability-flow ODE steps with underdamped Langevin corrector steps achieves total-variation accuracy $\varepsilon$ against the data distribution in $\tilde{\Theta}(L^2 \sqrt{d} / \varepsilon)$ iterations, under Lipschitz assumptions on both the true and the estimated score.

Let $d \ge 1$ and let $q_\star$ be a data distribution on $\mathbb{R}^d$ with forward Ornstein–Uhlenbeck marginals $q_t$, and let $s_t$ denote the score estimate used at time $t$. Chen, Chewi, Lee, Li, Lu, and Salim (NeurIPS 2023, §3.1) assume:

- **Assumption 1 (second moment bound).** $m_2^2 := \mathbb{E}_{q_\star}[\lVert \cdot \rVert^2] < \infty$.
- **Assumption 2 (Lipschitz score).** For all $t \in [0, T]$, the score $\nabla \ln q_t$ is $L$-Lipschitz for some $L \ge 1$.
- **Assumption 3 (Lipschitz score estimate).** For every $t$ at which the algorithms evaluate the score, the estimate $s_t$ is $L$-Lipschitz.
- **Assumption 4 (score estimation error).** For every such $t$, $\mathbb{E}_{q_t}[\lVert s_t - \nabla \ln q_t \rVert^2] \le \varepsilon_{\mathrm{sc}}^2$.

Interleaving probability-flow ODE predictor steps with Langevin corrector steps, with early stopping at $\delta \asymp \varepsilon^2 / (L^2 (d \vee m_2^2))$ and horizon $T = \Theta(\log((d \vee m_2^2)/\varepsilon^2))$, gives the following guarantees for the output law $\hat{q}$, measured against the data distribution $q_\star$:

1. **Overdamped Langevin corrector (DPOM, Theorem 2).** Under Assumptions 1–4, with predictor step $h_{\mathrm{pred}} = \tilde{\Theta}(\varepsilon / (L^2 d^{1/2}))$, corrector step $h_{\mathrm{corr}} = \tilde{\Theta}(\varepsilon^2 / (L^3 d))$ and $\varepsilon_{\mathrm{sc}} \le \tilde{O}(\varepsilon / \sqrt{L})$, one obtains $\mathrm{TV}(\hat{q}, q_\star) \le \varepsilon$ with total iteration complexity $\tilde{\Theta}(L^3 d / \varepsilon^2)$.

2. **Underdamped Langevin corrector (DPUM, Theorem 3).** Under Assumptions 1–4, with $h_{\mathrm{pred}} = \tilde{\Theta}(\varepsilon / (L^2 d^{1/2}))$, $h_{\mathrm{corr}} = \tilde{\Theta}(\varepsilon / (L^{3/2} d^{1/2}))$ and $\varepsilon_{\mathrm{sc}} \le \tilde{O}(\varepsilon / \sqrt{L})$, one obtains $\mathrm{TV}(\hat{q}, q_\star) \le \varepsilon$ with total iteration complexity $\tilde{\Theta}(L^2 d^{1/2} / \varepsilon)$, improving the dimension dependence from $d$ to $\sqrt{d}$ and the accuracy dependence from $1/\varepsilon^2$ to $1/\varepsilon$ relative to DPOM.

The authors leave open whether Assumption 3, on the estimated score, can be removed in the ODE setting.

## Depends on

- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)

## Proof depends on


- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)
- [One-step Wasserstein error of the exponential ODE predictor](exponential-ode-predictor-one-step-error.md)
- [Short-time KL regularization by overdamped Langevin diffusion](overdamped-langevin-kl-regularization.md)
- [Short-time KL regularization by underdamped Langevin diffusion](underdamped-langevin-kl-regularization.md)

## Related topics

- [Girsanov KL error bound for continuous reverse-time diffusion](reverse-ou-kl-bound.md): the continuous-time comparison with a full-horizon reverse SDE and a Lipschitz score field, which this result does not reduce to directly.

## Expansion

1. **Predictor error.** The [score increment estimate](ou-score-perturbation-along-flow.md) yields the [one-step Wasserstein bound](exponential-ode-predictor-one-step-error.md). Expand the score-derivative argument behind the increment estimate (Lemmas 1–3) and the accumulation of one-step errors over a short predictor epoch, including both the constant-step regime and the decreasing steps near the end of reverse time (Lemma 5).
2. **Corrector regularization.** For the exact diffusions, the [overdamped KL bound](overdamped-langevin-kl-regularization.md) has cost proportional to $W_2^2/\tau$, while the [underdamped KL bound](underdamped-langevin-kl-regularization.md) has cost proportional to $W_2^2/(\sqrt L\,\tau^3)$ at friction of order $\sqrt L$, where $\tau$ is the corrector duration. Both give TV control by Pinsker's inequality without assuming log-concavity. Expand the short-time inequalities invoked in Lemmas 6 and 9, the coupling and discretization bounds with estimated scores (Lemmas 7–8 and 10–11), and their combination into the implemented-corrector TV estimates (Theorems 4–5), with projection to position for the underdamped scheme.
3. **Iteration budget.** Derive the one-round TV bound and its accumulation over the two stages (Lemma 12 and §E). Account for Gaussian initialization (Lemma 13) and the terminal TV error from early stopping (the cited Lemma 6.4 of Lee, Lu, and Tan). Then balance the step sizes and count predictor and corrector steps to obtain $\widetilde O(L^2\sqrt d/\varepsilon)$ for DPUM (Theorem 3) and $\widetilde O(L^3d/\varepsilon^2)$ for DPOM (Theorem 2).

## Sources

- S. Chen, S. Chewi, H. Lee, Y. Li, J. Lu, and A. Salim, *The probability flow ODE is provably fast*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), Theorems 2 and 3. <https://proceedings.neurips.cc/paper_files/paper/2023/hash/d84a27ff694345aacc21c72097a69ea2-Abstract-Conference.html>
