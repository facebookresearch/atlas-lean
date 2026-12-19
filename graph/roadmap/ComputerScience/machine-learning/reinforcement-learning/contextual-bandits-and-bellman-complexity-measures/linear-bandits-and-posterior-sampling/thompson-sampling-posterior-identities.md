# Posterior identities for Thompson sampling regret and information gain

Fix a round $t$ of Thompson sampling in the Bayesian regret setting. Under the posterior before this round, put $q_a=P_t(A^*=a)$ and $S=\{a\in\mathcal A:q_a>0\}$. For $a,b\in S$ let $Q_a$ be the law of $Y_{t,a}$ under $P_t$ and $Q_{a\mid b}$ its law under $P_t$ given $A^*=b$.

The posterior expected one-round regret $\Delta_t$ and information gain $g_t$ about the optimal action satisfy, almost surely,

$$
\Delta_t=\sum_{a\in S}q_a\left(\mathbb E_t[R(Y_{t,a})\mid A^*=a]-\mathbb E_t[R(Y_{t,a})]\right)
$$

and

$$
g_t=\sum_{a\in S} q_a I_t(A^*;Y_{t,a})
=\sum_{a,b\in S}q_a q_b D(Q_{a\mid b}\,\|\,Q_a),
$$

where $D$ denotes relative entropy in nats. Only positive posterior masses enter the sums, so no conditional law at a null event is needed.

## Expansion

- Separate the conditional independence of the sampled action from the pair consisting of the optimal action and the current outcome vector.
- Establish the chain rule for adjoining the sampled action to an observation that need not be discrete (Fact 5).
- Prove the posterior KL decomposition $I_t(A^*;Y_{t,a})=\sum_{b\in S}q_b D(Q_{a\mid b}\,\|\,Q_a)$ for each $a\in S$ and general observations (Fact 6, Appendix C).

## Depends on

- [Bayesian regret with partial feedback](bayesian-regret-with-partial-feedback.md)
- [Information ratio of Thompson sampling](thompson-sampling-information-ratio.md)
- [Regular conditional distribution (measure-valued family)](../../../../../Probability/foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md): in nats here.
- [Relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measure Mutual Information prod eq zero](../../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/reference-output-kl-identity/measure-mutual-information-prod-eq-zero.md)
- [Conditional Mutual Information](../../../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/conditional-mutual-information.md): the definition for the chain rule, not the posterior KL decomposition.

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §3, Facts 4-6 and 8, pp. 9-10; §4, p. 11; §6.1, Proposition 2 and proof, pp. 14-15; Appendix C, pp. 24-25.
