# Guo–Shamai–Verdú I-MMSE identity for Gaussian channels

For any finite-variance signal $X$ observed through the additive Gaussian channel $Y_\gamma = \sqrt{\gamma}\, X + Z$ ($\gamma > 0$), the derivative of mutual information with respect to SNR $\gamma$ equals half the minimum mean-square error.

Let $d \ge 1$, let $X \in \mathbb{R}^d$ be a random vector with finite second moment $\mathbb{E}[\|X\|_2^2] < \infty$, and let $Z \sim \mathcal{N}(0, I_d)$ be independent of $X$. For every signal-to-noise ratio $\gamma \ge 0$, define the additive Gaussian channel output

$$
Y_\gamma := \sqrt{\gamma}\, X + Z,
$$

the mutual information $I(X; Y_\gamma)$ (measured in nats), and the minimum mean-square error

$$
\operatorname{MMSE}(X \mid Y_\gamma) := \mathbb{E}\Bigl[\bigl\|X - \mathbb{E}[X \mid Y_\gamma]\bigr\|_2^2\Bigr].
$$

**Theorem (Guo–Shamai–Verdú I-MMSE Relation, 2005, Theorem 1 and Theorem 2).** Under $\mathbb{E}[\|X\|_2^2] < \infty$:

1. (Exact SNR derivative.) The function $\gamma \mapsto I(X; Y_\gamma)$ is continuous on $[0, \infty)$, concave, and continuously differentiable on $(0, \infty)$ with derivative

$$
\frac{d}{d\gamma}\, I(X; Y_\gamma) = \frac{1}{2}\, \operatorname{MMSE}(X \mid Y_\gamma) \qquad \text{for all } \gamma > 0
$$

(and right-derivative $\frac{1}{2} \operatorname{Tr}(\operatorname{Cov}(X))$ at $\gamma = 0$).

2. (Integral form.) Since $I(X; Y_0) = 0$, for every $\gamma \ge 0$,

$$
I(X; Y_\gamma) = \frac{1}{2} \int_{0}^{\gamma} \operatorname{MMSE}(X \mid Y_s)\, ds.
$$

3. (Matrix / Bayes free-entropy form.) For a symmetric rank-one matrix channel $Y_\lambda = \sqrt{\frac{\lambda}{N}}\, X^* (X^*)^\top + Z$ where $Z$ is a symmetric Gaussian noise matrix with independent entries $Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $Z_{ii} \sim \mathcal{N}(0, 2)$ (so $Z / \sqrt{N} \sim \mathrm{GOE}(N)$), counting each off-diagonal entry once (SNR $\lambda / N$) and each diagonal entry with noise variance $2$ (SNR $\lambda / (2N)$) yields

$$
\frac{d}{d\lambda}\, \biggl(\frac{1}{N} I(X^*; Y_\lambda)\biggr) = \frac{1}{4 N^2}\, \mathbb{E}\Bigl[\bigl\|X^* (X^*)^\top - \mathbb{E}\bigl[X^* (X^*)^\top \mid Y_\lambda\bigr]\bigr\|_F^2\Bigr],
$$

linking the derivative of the limiting mutual information directly to the asymptotic Bayes-optimal matrix MMSE at every point of differentiability.

## Depends on

- [Mutual information of a joint probability measure](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md): mutual information $I(X; Y)$ of a joint probability measure
- [The conditional mean minimizes the expected squared error](../../../Probability/foundations/conditional-expectation-as-the-best-predictor/integral-sq-sub-cond-exp-le.md): minimum mean-square error attained by the conditional expectation $\mathbb{E}[X \mid Y_\gamma]$
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Nishimori identity relating $\operatorname{MMSE}$ to posterior overlap

## Proof depends on

- [Mutual information of the Gaussian channel as a difference of entropies](../../../InformationTheory/channel-coding/scalar-gaussian-channel/awgn-mutual-information-as-entropy-difference.md): expressing $I(X; Y_\gamma)$ as output differential entropy minus noise entropy
- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): Gaussian integration by parts (de Bruijn's identity) differentiating the heat-smoothed output density
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): rewriting the posterior Fisher information in terms of $\operatorname{MMSE}(X \mid Y_\gamma)$

## Sources

- D. Guo, S. Shamai, and S. Verdú, "Mutual Information and Minimum Mean-Square Error in Gaussian Channels", *IEEE Transactions on Information Theory* 51 (2005), 1261–1282, Theorems 1 and 2, [doi:10.1109/TIT.2005.844072](https://doi.org/10.1109/TIT.2005.844072).
