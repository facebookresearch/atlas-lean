# Early-stopped DDPM guarantee in total variation for compactly supported data

Let $c_0, c_1, C$ be the constants of the [early-stopped forward marginal](early-stopped-ou-marginal-target.md), and let $c$ and $C_2$ be the constants $c$ and $C$ of the [sampling guarantee for DDPM](tv-dist-ddpm-output-le.md). Let $q$ be a probability measure on $\mathbb{R}^d$ whose support lies in the closed ball $B(0, R)$ of radius $R \ge 1$, let $q_s$ be its [forward Ornstein–Uhlenbeck marginals](ou-marginal.md) and $\gamma^d$ the standard Gaussian on $\mathbb{R}^d$. Let $0 < \varepsilon_{W_2} \le c_0 \sqrt d$, let $t = c_1 \varepsilon_{W_2}^2/(\sqrt d\,(R \vee \sqrt d))$ and $L = \max\{1,\ C d R^2 (R \vee \sqrt d)^2/\varepsilon_{W_2}^4\}$. Suppose that

1. $h > 0$ and $0 \le m < N$ are such that $t = m h$ and $h \le c/L$, and $T = N h$;
2. $\varepsilon_{\mathrm{score}} \ge 0$, and the score estimates $s_{kh}$ are measurable and satisfy $\mathbb{E}_{q_{kh}}[\|s_{kh} - \nabla \ln q_{kh}\|^2] \le \varepsilon_{\mathrm{score}}^2$ for $k = m + 1, \dots, N$.

Let $p_{T - t}$ be the [output law](ddpm-output.md) of the DDPM sampler with step $h$ and $N - m$ steps, started at $\gamma^d$, that uses the estimate $s_{(m + j) h}$ wherever the run of $N - m$ steps uses an estimate at time $j h$. Then $W_2(q_t, q) \le \varepsilon_{W_2}$, for the [Wasserstein distance of order $2$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md), and

$$
\mathrm{TV}(p_{T - t}, q_t) \le C_2 \Bigl( \sqrt{\frac{C \sqrt d\, (R \vee \sqrt d)^3}{\varepsilon_{W_2}^2}}\; e^{-(T - t)} + \bigl(L \sqrt{d h} + L\, m_2(q_t)\, h\bigr) \sqrt{T - t} + \varepsilon_{\mathrm{score}} \sqrt{T - t} \Bigr),
$$

where $m_2(q_t)^2 = \mathbb{E}_{q_t}[\|x\|^2]$ and $\mathrm{TV}(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ is the [total variation distance](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md).

## Remarks

The source's claims beyond the statement above. Corollary 4 states: "Suppose that $q$ is supported on the ball of radius $R \ge 1$. Let $t \asymp \varepsilon_{W_2}^2/(\sqrt d\,(R \vee \sqrt d))$. Then, the output $p_{T-t}$ of DDPM is $\varepsilon_{\mathrm{TV}}$-close in TV to the distribution $q_t$, which is $\varepsilon_{W_2}$-close in $W_2$ to $q$, provided that the step size $h$ is chosen appropriately according to Theorem 2 and $N = \widetilde\Theta\bigl(\frac{d^3 R^4 (R \vee \sqrt d)^4}{\varepsilon_{\mathrm{TV}}^2 \varepsilon_{W_2}^8}\bigr)$ and $\varepsilon_{\mathrm{score}} \le \widetilde O(\varepsilon_{\mathrm{TV}})$" (Section 3.2, p. 7). Its $\widetilde\Theta$ and $\widetilde O$ leave constants and polylogarithmic factors unspecified.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Score of a density](log-density-score.md)
- [DDPM output law](ddpm-output.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Early-stopped forward marginal of compactly supported data](early-stopped-ou-marginal-target.md)
- [Sampling guarantee for score-based diffusion (DDPM)](tv-dist-ddpm-output-le.md)

## Proof depends on

- [Early-stopped forward marginal of compactly supported data](early-stopped-ou-marginal-target.md)
- [Sampling guarantee for score-based diffusion (DDPM)](tv-dist-ddpm-output-le.md)

## Expansion

The proof applies the DDPM guarantee to the target $q_t$ in place of $q$, with horizon $T - t = (N - m) h$, the score estimates $s_{(m + j)h}$, the Lipschitz constant $L$ and the bound on $\mathrm{KL}(q_t \,\|\, \gamma^d)$ of the early-stopped forward marginal; running the sampler for $N - m$ steps instead of $N$ is the early stopping. A good expansion adds pages for what that substitution needs and the graph does not state: that the forward marginals of $q_t$ are $(q_t)_s = q_{t + s}$ (the semigroup property of the Ornstein–Uhlenbeck process), and that for $t > 0$ the law $q_t$ has a smooth positive density and finite moments of every order, as the guarantee requires of its target.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Section 3.2, Corollary 4 and the sentences before it ("By substituting $q_t$ for this choice of $t$ in place of $q$ in Theorem 2, we obtain Corollary 4 below. We remark that taking $q_t$ as the new target corresponds to stopping the algorithm early: instead of running the algorithm backward for a time $T$, we run the algorithm backward for a time $T - t$ (note that $T - t$ should be a multiple of the step size $h$)"), p. 7, with Theorem 2 of Section 3.1. <https://par.nsf.gov/servlets/purl/10502932> In arXiv:2209.11215v3 it is Corollary 3.
