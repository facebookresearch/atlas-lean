# Information-theoretic analysis of Thompson sampling

**Theorem (Russo and Van Roy, Proposition 1).** In the finite Bayesian decision model of the [posterior information ratio](posterior-information-ratio.md), let $A^*$ be the optimal action chosen by the fixed tie rule, and let $A_t$ be chosen by Thompson sampling. Let $T\ge 1$ be an integer and let $\Gamma$ be a finite nonnegative real number. If the posterior information ratio satisfies $\Gamma_t\le\Gamma$ almost surely for every $t\in\{1,\ldots,T\}$, then the Bayesian regret satisfies

$$
\mathbb E\!\left[\sum_{t=1}^T\bigl(R(Y_{t,A^*})-R(Y_{t,A_t})\bigr)\right]\le\sqrt{\Gamma T H(A^*)}.
$$

Here $Y_{t,a}$ is the outcome associated with action $a$ in round $t$, $R$ is the reward function, and the expectation averages over the prior, the outcomes, and the policy randomization. The prior Shannon entropy is $H(A^*)=-\sum_{a\in\mathcal A}\mathbb P(A^*=a)\log\mathbb P(A^*=a)$, where $0\log 0=0$ and logarithms are natural. In particular, $H(A^*)\le\log|\mathcal A|$.

## Proof

Write $\delta_t$ for the posterior expected reward gap and $g_t$ for the posterior information gain. The ratio bound and its zero-denominator conventions give $\delta_t^2\le\Gamma g_t$, including when $g_t=0$. The tower property writes Bayesian regret as $\sum_{t=1}^T\mathbb E\delta_t$. Cauchy–Schwarz across rounds and then over histories gives

$$
\sum_{t=1}^T\mathbb E\delta_t\le\mathbb E\!\left[\sqrt{\Gamma T\sum_{t=1}^T g_t}\right]\le\sqrt{\Gamma T\sum_{t=1}^T\mathbb E g_t}\le\sqrt{\Gamma T H(A^*)}.
$$

The last inequality is the entropy budget. This argument does not use probability matching: the same implication holds for any policy in the model that satisfies the ratio bound.

## Consequences for feedback models

- **Finite bandit feedback.** For $K=|\mathcal A|$ actions, $\Gamma_t\le K/2$, giving Bayesian regret at most $\sqrt{KT H(A^*)/2}\le\sqrt{KT\log K/2}$. This is also the standard-basis specialization of the linear bound.
- **Linear bandit feedback.** If $\mathcal A\subset\mathbb R^d$ and the mean rewards under each outcome law are linear in the action, $\Gamma_t\le d/2$, giving Bayesian regret at most $\sqrt{dT H(A^*)/2}\le\sqrt{dT\log K/2}$.
- **Full information.** If $Y_{t,a}=(a,W_t)$ for every action $a$, with the same observation $W_t$ revealed whichever action is played, then $\Gamma_t\le 1/2$, giving Bayesian regret at most $\sqrt{T H(A^*)/2}$.

For the full-information bound, fix a history and write $\alpha_a=\mathbb P(A^*=a\mid\mathcal F_t)$, where $\mathcal F_t$ is the history before round $t$. For each $a$ with $\alpha_a>0$, let $D_a$ be the KL divergence from the posterior law of $W_t$ given $A^*=a$ to the unconditioned posterior law of $W_t$. Appending a fixed action label to $W_t$ leaves this divergence unchanged. The posterior information identity therefore gives $g_t=\sum_{a:\alpha_a>0}\alpha_a D_a$. Applying the bounded-reward mean inequality (Fact 9) to the reward $R(a,W_t)$ in each summand of the posterior regret identity gives

$$
0\le\delta_t\le\sum_{a:\alpha_a>0}\alpha_a\sqrt{D_a/2}\le\sqrt{g_t/2}.
$$

The last step is Jensen's inequality for the square root. This also handles zero information gain, since then $\delta_t=0$.

## Depends on

- [Posterior information ratio](posterior-information-ratio.md)

## Proof depends on

- [The entropy budget for learning the optimal action](optimal-action-entropy-budget.md)
- [Posterior regret and information identities for Thompson sampling](probability-matching-posterior-identities.md) (full-information consequence)
- [The information ratio bound for linear bandits](linear-bandit-information-ratio-bound.md) (finite and linear bandit consequences)

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §5, Proposition 1, pp. 12–13; §6.2, Fact 9, p. 15; §§6.3–6.5, Propositions 3–5, pp. 16–19. [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
