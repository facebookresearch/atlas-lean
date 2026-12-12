# Early-stopped forward marginal of compactly supported data

There are universal constants $c_0, c_1, C > 0$ such that the following holds. Let $q$ be a probability measure on $\mathbb{R}^d$ whose support lies in the closed ball $B(0, R)$ of radius $R \ge 1$, let $q_t$ be the law at time $t$ of the [forward Ornstein–Uhlenbeck process](ou-marginal.md) $dX = -X\,dt + \sqrt2\,dB$ started from $q$, and let $\gamma^d$ be the standard Gaussian on $\mathbb{R}^d$. Let $0 < \varepsilon \le c_0 \sqrt d$ and

$$
t = \frac{c_1\, \varepsilon^2}{\sqrt d\, (R \vee \sqrt d)}.
$$

Then

1. $W_2(q_t, q) \le \varepsilon$, where $W_2$ is the [Wasserstein distance of order $2$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md);
2. $\mathrm{KL}(q_t \,\|\, \gamma^d) \le C \sqrt d\, (R \vee \sqrt d)^3 / \varepsilon^2$, the [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) of $q_t$ with respect to $\gamma^d$;
3. for every $t' \ge t$, the [score](log-density-score.md) $\nabla \ln q_{t'}$ of $q_{t'}$ is $L$-Lipschitz with $L = C\, d R^2 (R \vee \sqrt d)^2 / \varepsilon^4$.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Score of a density](log-density-score.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Every coupling bounds the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-le-of-is-coupling.md)

## Expansion

The proof (Lemma 21 of the supplement) bounds $W_2^2(q, q_t) \le (1 - e^{-t})^2 \mathbb{E}_q[\|X_0\|^2] + (1 - e^{-2t}) d \lesssim R^2 t^2 + d t$ with the coupling $(X_0, e^{-t} X_0 + \sqrt{1 - e^{-2t}}\, Z)$, which needs $t \lesssim \min\{\varepsilon/R, \varepsilon^2/d\}$. A good expansion adds pages for the two results it cites, which the graph does not state: the short-time regularization $\mathrm{KL}(q_t \,\|\, \gamma^d) \le W_2^2(q, \gamma^d)/(4t)$ along the Ornstein–Uhlenbeck process (Otto and Villani, 2001, Corollary 2), used for item 2 with $W_2^2(q, \gamma^d) \lesssim W_2^2(q, \delta_0) + W_2^2(\gamma^d, \delta_0)$, and the two-sided Hessian bound $\frac{1}{1 - e^{-2t}} I_d - \frac{e^{-2t} R^2}{(1 - e^{-2t})^2} I_d \preceq -\nabla^2 \ln q_t(x) \preceq \frac{1}{1 - e^{-2t}} I_d$ along the process for data supported in $B(0, R)$ (Mikulincer and Shenfeld, 2022, Lemma 4), used for item 3.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Section 3.2, Lemma 3, p. 7, and Lemma 21 of the supplement with its proof, Appendix E, pp. 27–28. <https://par.nsf.gov/servlets/purl/10502932> In arXiv:2209.11215v3 it is Lemma 20. The source states it with $\varepsilon \ll \sqrt d$, $t \asymp \varepsilon^2/(\sqrt d\,(R \vee \sqrt d))$ and the bounds in items 2 and 3 up to universal constants ($\lesssim$); item 3 is its "for every $t' \ge t$, $q_{t'}$ satisfies Assumption 1 with $L \lesssim d R^2 (R \vee \sqrt d)^2 / \varepsilon^4$", Assumption 1 being that the score is $L$-Lipschitz.
