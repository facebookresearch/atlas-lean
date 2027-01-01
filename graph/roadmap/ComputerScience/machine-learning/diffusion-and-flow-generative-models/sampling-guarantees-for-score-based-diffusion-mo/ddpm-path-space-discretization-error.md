# Path-space discretization error for DDPM

This node collects the discretization estimate behind the DDPM sampling guarantee of Chen et al. Under the assumptions of that guarantee (a finite moment of order $2 + \eta$ of the data distribution $q$ for some $\eta > 0$, with $m_2^2 = \mathbb{E}_q[\|x\|^2]$; $L$-Lipschitz scores $\nabla \ln q_t$ of the forward marginals for every $t \ge 0$, with $L \ge 1$; and score estimates with $\mathbb{E}_{q_{kh}}[\|s_{kh} - \nabla \ln q_{kh}\|^2] \le \varepsilon^2$ for $k = 1, \dots, N$, where $\varepsilon \ge 0$), let $Q^{\leftarrow}_T$ be the law on path space of the time reversal on $[0, T]$ of the forward Ornstein–Uhlenbeck process started from $q$, and let $P^{q_T}_T$ be the law on path space of the sampler run in continuous time from $q_T$, with the score estimate frozen at the start of each step. If $h = T/N \lesssim 1/L$, then

$$
\mathrm{TV}(P^{q_T}_T, Q^{\leftarrow}_T)^2 \le \mathrm{KL}(Q^{\leftarrow}_T \,\|\, P^{q_T}_T) \lesssim \bigl(\varepsilon^2 + L^2 d h + L^2 m_2^2 h^2\bigr)\, T .
$$

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Score of a density](log-density-score.md)
- [DDPM sampler step](ddpm-step.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Continuous-time DDPM sampler path law](ddpm-sampler-path-law.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../../Probability/stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Lower semicontinuity of the Kullback–Leibler divergence on a metric space](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/lower-semicontinuity-under-weak-convergence/lower-semicontinuity-on-a-metric-space.md)
- [Pinsker's inequality, square-root form](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md)
- [Second-moment bound for the forward Ornstein–Uhlenbeck marginal](ou-forward-second-moment.md)
- [Second-moment bound for the forward Ornstein–Uhlenbeck score](ou-forward-score-second-moment.md)
- [Mean-square movement of the forward Ornstein–Uhlenbeck process](ou-forward-movement-bound.md)

## Expansion

1. **Path-law identifications.** Define $Q_T^{\leftarrow}$ by reversing the forward Ornstein–Uhlenbeck paths on $[0,T]$ and establish its SDE $dX_t=\{X_t+2\nabla\ln q_{T-t}(X_t)\}\,dt+\sqrt{2}\,dB_t$ with $X_0\sim q_T$. For the [continuous-time sampler path law](ddpm-sampler-path-law.md), identify the conditional transition from a point at $kh$ to the next grid time $(k+1)h$ with the [DDPM sampler step](ddpm-step.md), for $k=0,\ldots,N-1$.
2. **Score perturbation.** Establish the one-step pointwise bound used in Appendix B.2 for $\nabla\ln(q_{T-kh}/q_{T-t})$ when $kh\le t\le(k+1)h$. Combine it with the score-estimation error and the linked forward moment and movement bounds to show that the adapted drift $b_t=\sqrt{2}\{s_{T-kh}(X_{kh})-\nabla\ln q_{T-t}(X_t)\}$ has finite expected energy $\mathbb E_{Q_T^{\leftarrow}}\int_0^T\|b_t\|^2\,dt$ and to bound that energy quantitatively.
3. **Vector change of measure.** Establish the dimension-$d$ Girsanov statement of Theorem 9 for a $d$-dimensional Brownian motion $B$ and a progressively measurable $\mathbb R^d$-valued drift $b$ with finite expected energy under the reference law. For $L_t=\int_0^t\langle b_s,dB_s\rangle$, show that $L$ is a square-integrable martingale and that $\mathbb E\mathcal E(L)_T=1$ makes the stochastic exponential a martingale and $B_t-\int_0^t b_s\,ds$ a joint $d$-dimensional Brownian motion under the law with density $\mathcal E(L)_T$. The linked scalar bounded-drift result does not supply this joint statement.
4. **Localization and the KL limit.** Novikov's condition is not guaranteed. For $T_n=\inf\{t\in[0,T]:\int_0^t\|b_s\|^2\,ds\ge n\}\wedge T$, with $\inf\varnothing=+\infty$, verify normalization of the stopped exponential and identify the tilted law $P^n$ as the sampler until $T_n$ and the reverse dynamics thereafter. Use $\mathbb E_{Q_T^{\leftarrow}}L_{T_n}=0$ by optional stopping to obtain the stopped KL bound. For $0<a<T$, prove weak convergence of the pushforwards of $P^n$ to the pushforward of $P_T^{q_T}$ by $\pi_a(\omega)(t)=\omega(t\wedge(T-a))$. Apply KL lower semicontinuity and data processing to get $\mathrm{KL}((\pi_a)_\#Q_T^{\leftarrow}\,\|\,(\pi_a)_\#P_T^{q_T})\le\liminf_n\mathrm{KL}(Q_T^{\leftarrow}\,\|\,P^n)$. Finally, use uniform convergence of $\pi_a(\omega)$ to $\omega$ for each continuous path as $a\downarrow0$ and lower semicontinuity again to pass to the full path laws.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Appendix B: Theorem 10 and its proof (B.1–B.2), Lemmas 11 and 12 (B.4), and the score perturbation lemma, Lemma 17 (C.4). <https://par.nsf.gov/servlets/purl/10502932>
