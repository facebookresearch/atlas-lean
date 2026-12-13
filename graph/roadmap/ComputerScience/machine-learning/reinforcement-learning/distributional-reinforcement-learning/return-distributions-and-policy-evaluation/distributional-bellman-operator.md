# Distributional Bellman operator

The distributional Bellman operator of a policy $\pi$ maps a return-distribution function $\eta$ to the law of $R + \gamma G'$, where $(R, X')$ is drawn from the reward–transition kernel, $A'$ from $\pi$ at $X'$, and $G'$ from $\eta^{(X',A')}$ given $(R, X', A')$.

Let $\mathsf{p}$ be a [reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md) with a finite nonempty set of states $\mathcal{X}$, carrying the $\sigma$-algebra of all its subsets, and a finite nonempty set of actions $\mathcal{A}$, $\gamma \in [0,1)$ and $\pi$ a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md). For $r \in \mathbb{R}$ let $f_{r,\gamma}(t) = r + \gamma t$, and for a probability measure $\nu$ on $\mathbb{R}$ let $(f_{r,\gamma})_\# \nu$ be its pushforward, $(f_{r,\gamma})_\# \nu(B) = \nu(f_{r,\gamma}^{-1}(B))$. The operator $\mathcal{T}^\pi : \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}} \to \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$ on [return-distribution functions](../return-distributions-and-policy-evaluation/return-distribution-function.md) is

$$(\mathcal{T}^\pi \eta)^{(x,a)}(B) = \sum_{(x',a') \in \mathcal{X} \times \mathcal{A}} \pi(a' \mid x') \int_{\mathbb{R}} (f_{r,\gamma})_\# \eta^{(x',a')}(B) \, \mathsf{p}(dr, x' \mid x,a)$$

for Borel sets $B \subseteq \mathbb{R}$, with $\mathsf{p}(\cdot, x' \mid x,a)$ the [reward measures](../reward-measure.md). Writing $S_\gamma(t) = \gamma t$ and $*$ for convolution, with $P(x' \mid x,a)$ the [next-state masses](../transition-prob.md) and $\rho_{x,a,x'}$ the [conditional reward laws](../cond-reward-law.md), the same measure is

$$(\mathcal{T}^\pi \eta)^{(x,a)} = \sum_{(x',a') : P(x' \mid x,a) > 0} P(x' \mid x,a) \, \pi(a' \mid x') \; \rho_{x,a,x'} * (S_\gamma)_\# \eta^{(x',a')}.$$

In random-variable form this is $(\mathcal{T}^\pi \eta)^{(x,a)} = \text{law of } R + \gamma G'$ with $(R, X') \sim \mathsf{p}(\cdot \mid x,a)$, $A' \sim \pi(\cdot \mid X')$, and $G'$ of law $\eta^{(x',a')}$ conditionally on $(R, X', A') = (r, x', a')$. The next return $G'$ is drawn with fresh randomness conditionally on the selected pair $(X', A')$, and it is conditionally independent of $R$ given $(X', A')$. For a [product kernel](../law-eq-prod-iff.md) this is the operator of Bellemare, Dabney and Munos, in which the reward is independent of the successor $X'$; for a joint kernel $R$ and $X'$ may be dependent.

$\mathcal{T}^\pi$ is defined on all return-distribution functions. If $1 \le q < \infty$ and the [reward moment](../reward-moment.md) $M_q$ is finite, it maps $\mathscr{P}_q(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$ into itself. For $\gamma = 0$, $(\mathcal{T}^\pi \eta)^{(x,a)}$ is the reward marginal $\mathsf{p}(\cdot \times \mathcal{X} \mid x,a)$ whatever $\eta$ is.

*Formalization note.* The Lean definition states only the defining formula for $(\mathcal{T}^\pi \eta)^{(x,a)}(B)$. It does not state that $\mathcal{T}^\pi$ maps $\mathscr{P}_q(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$ into itself when the reward moment $M_q$ is finite. It also does not state the equivalent convolution and random-variable forms or the reduction to the reward marginal for $\gamma = 0$.

## Expansion

The integrand $r \mapsto \eta^{(x',a')}(\{t : r + \gamma t \in B\})$ is measurable because $(r,t) \mapsto \mathbf{1}_B(r + \gamma t)$ is jointly measurable (Tonelli). The total mass is $\sum_{x',a'} \pi(a' \mid x') P(x' \mid x,a) = 1$, so the result is a probability measure, and $\sigma$-additivity follows by monotone convergence. The convolution form groups the integral by next state: $\int (f_{r,\gamma})_\# \nu \, \mathsf{p}(dr, x' \mid x,a) = \mathsf{p}(\cdot, x' \mid x,a) * (S_\gamma)_\# \nu$, and pairs with $P(x' \mid x,a) = 0$ contribute the zero measure. For moments, Minkowski's inequality in the random-variable form gives $\|R + \gamma G'\|_{L^q} \le M_q + \gamma \max_{(x',a')} (\int |t|^q \eta^{(x',a')}(dt))^{1/q}$.

**Next return and successor (derived here, not part of the statement).** The next return $G'$ is not independent of $X'$ in general, even for a product kernel: with reward $0$, one action, two equally likely successors $x'_0, x'_1$ and $\eta^{(x'_0, a)} = \delta_0$, $\eta^{(x'_1, a)} = \delta_1$, the pair $(X', G')$ takes only the values $(x'_0, 0)$ and $(x'_1, 1)$.

**Moment invariance and the source.** Gerstenberg, Neininger and Spiegel's Remark 3 (checked once; unverified) records, in the state-action encoding of their Example 2 (not read; unverified) and for $\gamma \in (0,1)$, that the operator maps $q$-integrable laws into themselves when the rewards have finite $q$-th moments, and attributes this to Bellemare, Dabney and Munos. For $\gamma = 0$ the image is the reward marginal $\mathsf{p}(\cdot \times \mathcal{X} \mid x,a)$, whose $q$-th moment is at most $M_q^q$, so the claim holds there too.

Statement prerequisites:

- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Convolution of probability measures](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md)
- [Reward measure of a reward–transition kernel at a next state](../reward-measure.md)
- [Next-state masses of a reward–transition kernel](../transition-prob.md)
- [Conditional reward law of a reward–transition kernel](../cond-reward-law.md)
- [Product reward–transition kernels](../law-eq-prod-iff.md)
- [Reward moment of a reward–transition kernel](../reward-moment.md)
- [Has Finite Moment](../has-finite-moment.md)

Proof prerequisites:

- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [The next-state masses of a reward–transition kernel form a stochastic MDP](../transition-prob-stochastic.md)
- [Conditional reward laws of a reward–transition kernel as normalized slices](../cond-reward-law-eq-smul.md)

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 3.3, eqs. (4)–(5) and the independence assumption after them.
- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 2.3, Definition 1 (pushforward measures) and eq. (3).
- J. Gerstenberg, R. Neininger and D. Spiegel, *On solutions of the distributional Bellman equation*, Electronic Research Archive 31(8) (2023) 4459–4483, <https://doi.org/10.3934/era.2023228>; numbers from the published version, which agree with arXiv:2202.00081v3 (not read; unverified): Section 1.2, eq. (1.5) (not read; unverified), and Remark 3 (checked once; unverified) with the encoding of Example 2 (not read; unverified) (for $\gamma \in (0,1)$, the operator maps $q$-integrable laws into themselves when the rewards have finite $q$-th moments; the remark attributes this to Bellemare, Dabney and Munos).
