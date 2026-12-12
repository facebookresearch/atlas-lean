# Conditional mutual information (CMI) of a learning algorithm

Given a $2n$-element i.i.d. supersample $\tilde{Z}$ and uniform binary selector $U \in \{0,1\}^n$, the conditional mutual information $\mathrm{CMI}_\mu(\mathcal{A})$ measures the information leaked about $U$ given $\tilde{Z}$.

Let $n \ge 1$, let $\mu$ be a data distribution on $\mathcal{Z}$, and let $\mathcal{A}$ be a (possibly randomized) learning algorithm mapping $\mathcal{Z}^n$ to $\mathcal{W}$.

Construct the **supersample experiment** as follows:

1. Draw a supersample matrix $\tilde{Z} = (\tilde{Z}_{i, b}) \sim \mu^{\otimes (n \times 2)}$ indexed by $i \in \{1, \dots, n\}$ and $b \in \{0, 1\}$.
2. Independently draw a uniform selector vector $U = (U_1, \dots, U_n) \sim \operatorname{Unif}(\{0, 1\}^n)$.
3. Form the training sample $\tilde{Z}_U$ with $i$-th entry $\tilde{Z}_{i, U_i}$ and the ghost sample $\tilde{Z}_{\bar{U}}$ with $i$-th entry $\tilde{Z}_{i, 1 - U_i}$.
4. Run the algorithm on $\tilde{Z}_U$ (with fresh internal randomness independent of $\tilde{Z}, U$) to obtain $W = \mathcal{A}(\tilde{Z}_U)$.

The **conditional mutual information (CMI)** of $\mathcal{A}$ with respect to $\mu$ is

$$
\mathrm{CMI}_\mu(\mathcal{A}) = I(W; U \mid \tilde{Z}) = \mathbb{E}_{\tilde{Z}}\Bigl[D_{\mathrm{KL}}\bigl(P_{W, U \mid \tilde{Z}} \,\|\, P_{W \mid \tilde{Z}} \otimes P_U\bigr)\Bigr].
$$

Because $U$ ranges over the finite set $\{0, 1\}^n$, $\mathrm{CMI}_\mu(\mathcal{A}) \in [0, n \log 2]$ is always finite in nats, avoiding the $I(S; W) = +\infty$ vacuity of unconditional mutual information on deterministic continuous algorithms.

## Depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Conditional information from marginal kernels](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/conditional-information-from-marginal-kernels.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)

## Proof depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Conditional information from marginal kernels](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/conditional-information-from-marginal-kernels.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)

## Sources

- T. Steinke and L. Zakynthinou, *Reasoning about generalization via conditional mutual information*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 3437–3456, Definition 1.1. <https://proceedings.mlr.press/v125/steinke20a.html>
