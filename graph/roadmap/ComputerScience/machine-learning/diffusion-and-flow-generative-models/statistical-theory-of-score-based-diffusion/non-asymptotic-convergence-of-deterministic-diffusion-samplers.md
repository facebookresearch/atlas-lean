# Non-asymptotic convergence of deterministic and stochastic diffusion samplers

For data with bounded support, explicit discrete-time probability-flow and DDPM-type diffusion samplers driven by approximate scores reach total-variation error of order d^2/T and d^2/sqrt T, plus score and Jacobian estimation terms.

**Theorem (non-asymptotic convergence of diffusion samplers).** Let $X_0 \sim p_{\mathrm{data}}$ on $\mathbb{R}^d$ be absolutely continuous with $\mathbb{P}(\|X_0\|_2 \le R) = 1$ for $R = T^{c_R}$, where $c_R > 0$ is a fixed constant. For $1 \le t \le T$ the forward process is $X_t = \sqrt{\alpha_t} X_{t-1} + \sqrt{1 - \alpha_t} W_t$ with independent $W_t \sim N(0, I_d)$, $q_t$ the law of $X_t$ and $\bar\alpha_t = \prod_{s \le t} \alpha_s$. The learning rates are, for large enough numerical constants $c_0, c_1$,

$$
\beta_1 = 1 - \alpha_1 = T^{-c_0}, \qquad \beta_t = 1 - \alpha_t = \frac{c_1 \log T}{T} \min\Bigl\{ \beta_1 \Bigl( 1 + \frac{c_1 \log T}{T} \Bigr)^{t}, 1 \Bigr\} \quad (t \ge 2).
$$

Let $s^\star_t = \nabla \log q_t$ and let estimates $s_t$ satisfy $\frac1T \sum_{t=1}^T \mathbb{E}_{X \sim q_t} \|s_t(X) - s^\star_t(X)\|_2^2 \le \varepsilon_{\mathrm{score}}^2$ (Assumption 1). Both samplers start from $Y_T \sim N(0, I_d)$, and $p_1$ denotes the law of their output $Y_1$.

1. (Deterministic sampler.) Assume in addition that each $s_t$ is continuously differentiable with $\frac1T \sum_{t=1}^T \mathbb{E}_{X \sim q_t} \|J_{s_t}(X) - J_{s^\star_t}(X)\| \le \varepsilon_{\mathrm{Jacobi}}$ (Assumption 2), and set $Y_{t-1} = \frac{1}{\sqrt{\alpha_t}} \bigl( Y_t + \frac{1 - \alpha_t}{2} s_t(Y_t) \bigr)$. Then for a universal constant $C_1$

$$
\operatorname{TV}(q_1, p_1) \le C_1 \frac{d^2 \log^4 T}{T} + C_1 \frac{d^6 \log^6 T}{T^2} + C_1 \sqrt{d \log^3 T} \, \varepsilon_{\mathrm{score}} + C_1 \, d (\log T) \, \varepsilon_{\mathrm{Jacobi}} .
$$

2. (Stochastic sampler.) Set $Y_{t-1} = \frac{1}{\sqrt{\alpha_t}} \bigl( Y_t + (1 - \alpha_t) s_t(Y_t) \bigr) + \sigma_t Z_t$ with independent $Z_t \sim N(0, I_d)$ and $\sigma_t^2 = \frac{1}{\alpha_t} - 1$. If $T \ge C_2 d^4 \log^6 T$ for a large enough constant $C_2$, then

$$
\operatorname{TV}(q_1, p_1) \le \sqrt{\tfrac12 \operatorname{KL}(q_1 \,\|\, p_1)} \le C_1 \frac{d^2 \log^3 T}{\sqrt T} + C_1 \sqrt d \, \varepsilon_{\mathrm{score}} \log^2 T .
$$

Both bounds compare the sampler output with $q_1$, the law of $X_1$, not with the data law; how close $q_1$ is to $p_{\mathrm{data}}$ depends on the data law and is not quantified here. Accelerated variants that need estimates of additional objects are not part of this page.

## Expansion

Both results compare the reverse chain with the forward chain step by step through density ratios, without stochastic calculus. For the deterministic map $\Phi_t$, the change-of-variables formula brings in its Jacobian, which is why the Jacobian error appears and why an $\ell^2$ score error alone does not suffice; the stochastic update adds Gaussian noise and is controlled in relative entropy, which telescopes over the steps. The schedule makes $(1 - \alpha_t)/(1 - \bar\alpha_t)$ of order $\log T / T$, which sets the discretization terms; the second-order term $d^6 \log^6 T / T^2$ is dominated by the first once $T \gtrsim d^4 \log^2 T$. Pages needed: the forward process and its marginals, the learning-rate schedule and its properties, the one-step density-ratio bounds for both updates, and the telescoping of relative entropy.

## Depends on

- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)
- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)

## Proof depends on

- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)
- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)

## Sources

- G. Li, Y. Wei, Y. Chen and Y. Chi, *Towards non-asymptotic convergence for diffusion-based generative models*, International Conference on Learning Representations (ICLR 2024), 2024; numbering of arXiv:2306.09251v3, Assumptions 1 and 2, schedule (22) and Theorems 1 and 3. <https://arxiv.org/abs/2306.09251v3>
