# Thompson sampling for linear contextual bandits

Thompson sampling with a suitably inflated Gaussian posterior achieves regret $\widetilde O(d^{3/2}\sqrt T)$ with high probability for stochastic contextual bandits with linear payoffs.

**Theorem (Thompson sampling for linear contextual bandits).** At each round $t \le T$ the learner observes context vectors $b_1(t), \dots, b_N(t) \in \mathbb{R}^d$ with $\|b_i(t)\| \le 1$, chosen by an adaptive adversary, picks an arm $a(t)$ and receives reward $r_t = \langle b_{a(t)}(t), \mu \rangle + \eta_t$, where $\|\mu\| \le 1$ and $\eta_t$ is conditionally $R$-sub-Gaussian given the past with $R \ge 1$; noise with a smaller proxy is also $1$-sub-Gaussian, so the algorithm is run with $\max\{R, 1\}$ in place of $R$. This floor matters because the ridge estimate carries a regularization bias of order $\|\mu\| \le 1$ in the confidence radius $\ell_t = R\sqrt{d \ln(t^3/\delta)} + 1$, which the inflation $v$ must dominate; for small $R$ it does not. Thompson sampling sets $B(t) = I_d + \sum_{s < t} b_{a(s)}(s) b_{a(s)}(s)^\top$ and $\hat\mu(t) = B(t)^{-1} \sum_{s < t} b_{a(s)}(s) r_s$, samples

$$
\tilde\mu(t) \sim N\bigl( \hat\mu(t), \, v^2 B(t)^{-1} \bigr), \qquad v = R \sqrt{9 \, d \ln(t/\delta)},
$$

and plays $a(t) = \operatorname*{arg\,max}_i \langle b_i(t), \tilde\mu(t) \rangle$. Then for every $T \ge 2$ and $\delta \in (0, 1)$, with probability at least $1 - \delta$ the regret satisfies

$$
\mathcal{R}(T) = O\Bigl( d^{3/2} \sqrt{T} \Bigl( \ln T + \sqrt{\ln T \, \ln\tfrac{1}{\delta}} \Bigr) \Bigr) \quad \text{and} \quad \mathcal{R}(T) = O\Bigl( d \sqrt{T \log N} \Bigl( \ln T + \sqrt{\ln T \, \ln\tfrac{1}{\delta}} \Bigr) \Bigr),
$$

that is, $\widetilde O(d^{3/2} \sqrt T)$, or $\widetilde O(d \sqrt{T \log N})$ with $N$ arms, within a factor $\sqrt d$ (or $\sqrt{\log N}$) of the $\Omega(d \sqrt T)$ lower bound.

## Expansion

The inflation $v > 0$ is essential: with noiseless rewards and $v = 0$ the sample equals the ridge estimate, and for two fixed contexts $e_1, e_2$ with $\mu = (\frac14, \frac34)$ and ties broken toward $e_1$ the algorithm plays $e_1$ forever, with regret $T/2$. The analysis splits arms at each round into saturated arms, whose gap exceeds a multiple of their confidence width, and unsaturated ones; anti-concentration of the inflated Gaussian sample shows the optimal arm is outranked by its sample with constant probability, so the probability of playing an unsaturated arm is bounded below, and a supermartingale argument turns this into a regret bound via the elliptical potential lemma. Pages needed: the self-normalized confidence ellipsoid, Gaussian concentration and anti-concentration for the sampled parameter, the saturated/unsaturated arm decomposition, the super-martingale argument and Azuma's inequality, and the elliptical potential lemma.

## Depends on

- [Confidence ellipsoid of regularized least squares](../../multi-armed-bandits/linear-bandits/confidence-ellipsoid-of-regularized-least-squares.md)
- [Bernoulli Thompson sampling](../../../../bayesian-inference-and-sampling/thompson-sampling/thompson-sampling.md)

## Proof depends on

- [Confidence ellipsoid of regularized least squares](../../multi-armed-bandits/linear-bandits/confidence-ellipsoid-of-regularized-least-squares.md)
- [Bernoulli Thompson sampling](../../../../bayesian-inference-and-sampling/thompson-sampling/thompson-sampling.md)

## Sources

- S. Agrawal and N. Goyal, *Thompson sampling for contextual bandits with linear payoffs*, Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(3), 127-135, 2013; numbering of arXiv:1209.3352v4, Theorem 1. <https://arxiv.org/abs/1209.3352v4>
