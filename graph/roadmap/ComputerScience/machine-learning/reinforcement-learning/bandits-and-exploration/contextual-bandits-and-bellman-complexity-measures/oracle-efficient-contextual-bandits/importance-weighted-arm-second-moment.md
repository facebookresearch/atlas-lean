# Second moment of an importance-weighted arm reward

Let $K>1$ and $T\ge 1$ be integers. Fix a reward table $x\in[0,1]^{T\times K}$ before play and a bandit policy.
In each round $t\in\{1,\ldots,T\}$ let $p_j(t)$ be the probability of choosing arm $j$ given the history of arms and
observed rewards through round $t-1$. Assume that all these probabilities are positive almost surely under the
policy's action law on $x$.

Fix a round $t$ and an arm $j\in\{1,\ldots,K\}$. Write $\hat x_j(t)$ for the importance estimate of $x_j(t)$,
which is $x_j(t)/p_j(t)$ if the policy draws $j$ and zero otherwise. Write $\mathbb E_{t-1}$ for the mean over
the current draw with the preceding history fixed. Almost surely, the conditional second moment and variance satisfy

$$
\mathbb E_{t-1}[\hat x_j(t)^2] = \frac{x_j(t)^2}{p_j(t)},\qquad
\mathbb E_{t-1}\big[(\hat x_j(t)-\mathbb E_{t-1}[\hat x_j(t)])^2\big]
= \frac{x_j(t)^2(1-p_j(t))}{p_j(t)}.
$$

## Depends on

- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [Policy for an oblivious adversarial bandit](../../multi-armed-bandits/oblivious-adversarial-bandit-model/policy.md)
- [History of play on a reward table](../../multi-armed-bandits/oblivious-adversarial-bandit-model/history.md)
- [Action law of a policy on a reward table](../../multi-armed-bandits/oblivious-adversarial-bandit-model/action-law.md)
- [Importance Estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)
- [Expectation under a probability mass function](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)

## Proof depends on

- [Importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)
- [Expectation on a finite type](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-eq-sum.md)

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*](https://tor-lattimore.com/downloads/book/book.pdf), Cambridge University Press (2020), authors' online edition (PDF dated 12 August 2024; its page numbers differ from the print edition), Section 11.1, pp. 148–149 (play on a fixed reward table), and Section 11.2, pp. 150–151 (positive probabilities, estimator (11.3), conditional mean (11.4) and the second moment and variance calculation in (11.5)).
