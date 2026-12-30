# The entropy budget for learning the optimal action

In the finite Bayesian decision model, let $A^*$ be the benchmark optimal action and let $Z_t$ be the pair of the action and observed outcome in round $t$. For any policy in the model and any integer $T\ge 1$, the posterior information gains $g_t=I_t(A^*;Z_t)$ satisfy

$$
\sum_{t=1}^T\mathbb E[g_t]=H(A^*)-H(A^*\mid Z_1,\ldots,Z_T)\le H(A^*).
$$

Here $H(A^*)$ is the entropy of the prior law of $A^*$, and $H(A^*\mid Z_1,\ldots,Z_T)$ is the expected entropy of its law conditional on the complete transcript through time $T$. Both are finite because the action set is finite.

## Proof

Let $q_t$ be the conditional law of $A^*$ given the history $\mathcal F_t=\sigma(Z_1,\ldots,Z_{t-1})$ and let $h$ denote the entropy of a probability vector. By the posterior entropy-reduction formula and the tower property, $\mathbb E[g_t]=\mathbb E[h(q_t)]-\mathbb E[h(q_{t+1})]$. Summing telescopes. The initial history is trivial, so $\mathbb E[h(q_1)]=H(A^*)$. The remaining term $\mathbb E[h(q_{T+1})]$ is the conditional entropy given the full transcript and is nonnegative. This is the mutual-information chain rule for the transcript written as successive entropy reductions.

## Depends on

- [Posterior information ratio](posterior-information-ratio.md)

## Proof depends on

- [Posterior information ratio](posterior-information-ratio.md) (the posterior entropy-reduction formula for $g_t$)

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §3, Facts 1, 3 and 5, pp. 8–9; §3.1, p. 10; §5, proof of Proposition 1, p. 13. [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
