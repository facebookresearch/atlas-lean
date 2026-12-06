# Girsanov KL error bound for continuous reverse-time diffusion

By Girsanov's theorem and the data-processing inequality, the KL divergence between data $q$ and the continuous reverse-time diffusion driven by an approximate score $s_t$ is bounded by the KL divergence of the path measures; under further hypotheses this is $\mathrm{KL}(q_T \| \gamma^d)$ plus the integrated $L^2$ score error.

Let $d \ge 1$ and $T > 0$, let $q$ be a data distribution on $\mathbb{R}^d$ with forward OU marginals $(q_t)_{t \in [0, T]}$, and let $s : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$ be an approximate score field. Compare the exact reverse-time OU diffusion

$$
d\bar{X}_t = \bigl(\bar{X}_t + 2 \nabla \log q_{T - t}(\bar{X}_t)\bigr) dt + \sqrt{2} \, d\bar{W}_t, \qquad \bar{X}_0 \sim q_T,
$$

whose terminal law is $\operatorname{Law}(\bar{X}_T) = q$, with the approximate reverse-time diffusion

$$
d\hat{X}_t = \bigl(\hat{X}_t + 2 s_{T - t}(\hat{X}_t)\bigr) dt + \sqrt{2} \, d\bar{W}_t, \qquad \hat{X}_0 \sim \gamma^d = \mathcal{N}(0, I_d),
$$

with terminal law $p_T = \operatorname{Law}(\hat{X}_T)$.

The two terminal laws are related through the path measures $\mathbf{Q}$ and $\mathbf{P}$ of the two diffusions on $C([0, T], \mathbb{R}^d)$: by the data-processing inequality, $\mathrm{KL}(q \,\|\, p_T) \le \mathrm{KL}(\mathbf{Q} \,\|\, \mathbf{P})$.

## Depends on

- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)
- [Anderson's reverse-time stochastic differential equation](../flow-matching-and-probability-flow-ode/anderson-reverse-time-sde.md)

## Proof depends on

- [Pinsker's inequality for the total variation norm](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process.md)
- [Anderson's reverse-time stochastic differential equation](../flow-matching-and-probability-flow-ode/anderson-reverse-time-sde.md)
- [Exponential TV and $W_2$ mixing of the OU process from KL decay](ou-kl-exponential-decay-and-talagrand-t2.md)

## Expansion

Derived here, not stated in this form by a cited source: Chen et al.'s path-space calculation (2023, Section 5.2) uses a score frozen at grid points and compares processes both initialized at $q_T$, while the bound below uses a continuously evaluated score and two initial laws, and it needs hypotheses (for example Novikov's condition) that are not specified here.

Under Novikov's condition (or the localization argument of Chen et al., 2023, Theorem 2 / Section 5.2), Girsanov's theorem on path space and the chain rule for KL divergence yield

$$
\mathrm{KL}(q \,\|\, p_T) \le \mathrm{KL}\bigl(\mathbf{Q} \,\|\, \mathbf{P}\bigr) \le \mathrm{KL}(q_T \,\|\, \gamma^d) + \int_{0}^{T} \mathbb{E}_{X_t \sim q_t}\Bigl[\bigl\|s_t(X_t) - \nabla \log q_t(X_t)\bigr\|_2^2\Bigr] dt,
$$

where $\mathbf{Q}$ and $\mathbf{P}$ are the respective path measures on $C([0, T], \mathbb{R}^d)$ (with equality in the second step under Novikov's condition). (The prefactor is $1$: the drift difference is $2(s - \nabla \log q)$ and the diffusion coefficient is $\sqrt{2}$, so the squared drift-to-noise ratio is $(2/\sqrt{2})^2 \|s - \nabla \log q\|_2^2 = 2\|s - \nabla \log q\|_2^2$, and the factor $1/2$ in Girsanov's entropy formula gives coefficient $1$.) By Pinsker's inequality, this immediately gives $\mathrm{TV}(q, p_T) \le \sqrt{\frac{1}{2} \mathrm{KL}(q \,\|\, p_T)}$, showing that $L^2$-accurate score matching directly controls sampling divergence without requiring log-concavity.

A complete expansion formalizes the path-space Girsanov reduction of Chen et al. (2023):

1. **Disintegration of path-space KL by initial law.** Split $\mathrm{KL}(\mathbf{Q} \| \mathbf{P})$ into $\mathrm{KL}(q_T \| \gamma^d)$ plus $\mathbb{E}_{q_T}[\mathrm{KL}(\mathbf{Q}_x \| \mathbf{P}_x)]$.
2. **Girsanov Radon–Nikodym derivative (with localization).** Under Novikov's condition or stopping-time localization $\tau_k$, bound $\mathrm{KL}(\mathbf{Q}_x \| \mathbf{P}_x)$ by $\int_0^T \mathbb{E}[\|s_{T-t} - \nabla \log q_{T-t}\|_2^2]\, dt$.
3. **Data-processing inequality.** Project path measures onto the terminal marginal at $t = T$ to obtain $\mathrm{KL}(q \| p_T) \le \mathrm{KL}(\mathbf{Q} \| \mathbf{P})$.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim, and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, Eleventh International Conference on Learning Representations (ICLR 2023), Section 5.2 and Theorem 2. <https://openreview.net/forum?id=zyLVMgsZ0U_>
