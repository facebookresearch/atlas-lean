# Exp4 estimates each expert's reward without bias

Fix positive integers $K,N,T$, a reward table $x\in[0,1]^{T\times K}$ and $N$ experts. Each expert $i$ gives a
probability vector $\xi^i(t)$ on the $K$ arms in each round $t$. Fix the table and all advice before play, and
include an expert assigning every arm probability $1/K$ in every round.

Run Exp4 with $0<\gamma\le 1$. For arm $j$, let $\hat x_j(t)$ be its importance estimate in round $t$: the reward
$x_j(t)$ divided by Exp4's sampling probability $p_j(t)$ if $j$ is drawn, and zero otherwise. For every expert
$k\in\{1,\ldots,N\}$ and round $t\in\{1,\ldots,T\}$, the expert estimate $\hat y_k(t)$ satisfies

$$
\mathbb E[\hat y_k(t)]
= \mathbb E\left[\sum_{j=1}^K \xi^k_j(t)\hat x_j(t)\right]
= \sum_{j=1}^K \xi^k_j(t)x_j(t),
$$

where the expectations use Exp4's action law on $x$.

## Depends on

- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Action law of a policy on a reward table](../../multi-armed-bandits/oblivious-adversarial-bandit-model/action-law.md)
- [Importance Estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)
- [Expectation under a probability mass function](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)

## Proof depends on

- [Importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)
- [Expectation of a finite sum](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-sum.md)
- [Homogeneity of expectation on a finite type](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-const-mul.md)
- [Product formula for the action law of a bandit policy](../../multi-armed-bandits/action-law-of-a-bandit-policy-on-a-fixed-reward-table.md), for the marginal of the action law on the first $t$ rounds, which carries the expectation in round $t$ from the action law of $t$ rounds to the full action law.
- [Expectation under a bind of probability mass functions on finite types](../../../../../../Probability/distributions/discrete/expect-bind.md), applied to the recursive definition of the action law, in which the last arm is drawn from Exp4's distribution at the history of the earlier rounds: together with the change of variables below, it gives the expectation under the action law of $t$ rounds as the expectation over the first $t-1$ arms of the conditional expectation over the last arm.
- [Change of variables for expectation](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-map.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, [*The Nonstochastic Multiarmed Bandit Problem*](https://cesa-bianchi.di.unimi.it/Pubblicazioni/J18.pdf), SIAM Journal on Computing 32(1) (2002), 48–77, published text, Section 2, pp. 51–52 (rewards and expectations), Section 3, equation (11), p. 55 (conditional mean of the arm estimate), and Section 7, Theorem 7.1 and Figure 5, pp. 65–66 (fixed expert sequences and Exp4), proof on p. 67 (expectation of the estimate for expert $k$).
