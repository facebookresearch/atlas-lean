# Sandwich bounds for categorical policy evaluation

Rowland and coauthors compare the sampled return laws with two deterministic bounds: $L_k$ starts at the bottom grid point and $U_k$ at the top, and both move halfway toward their projected Bellman updates at each step. In Lemma 6 the authors state that, under the [policy-evaluation hypotheses of Theorem 1](../categorical-policy-evaluation-converges.md), for every $k$ there is a finite random time after which $L_k \preceq \eta_t \preceq U_k$ holds almost surely. Here $\preceq$ is first-order stochastic dominance at every state–action pair.

The comparison separates the effect of the step sizes from the error in each sampled update:

- [Comparison law for a frozen endpoint bound](comparison-law.md)
- [Accumulated sampling noise after a restart](accumulated-noise.md)
- [CDF bounds for the sampled iterate](cdf-comparison.md)
- [Tightening one sandwich when the accumulated noise vanishes](tightening-step.md)

For the stochastic part of the argument, see [conditional centering of the projected target](../sampled-categorical-target-is-unbiased.md) and [Tsitsiklis’s scalar noise-averaging lemma](../../../../../not-yet-classified/noise-averaging/ae-tendsto-zero.md).

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, [*An Analysis of Categorical Distributional Reinforcement Learning*](https://proceedings.mlr.press/v84/rowland18a.html), AISTATS 2018, [supplement](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf), §§9.1–9.3, Lemmas 5–6.
- J. N. Tsitsiklis, [*Asynchronous Stochastic Approximation and Q-Learning*](https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf), *Machine Learning* 16 (1994), §3, Lemma 1, and §5, pp. 194–195.
