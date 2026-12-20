# Information-theoretic analysis of Thompson sampling

If the information ratio of Thompson sampling is bounded by $\Gamma$, its Bayesian regret over $T$ rounds is at most $\sqrt{\Gamma H(A^*) T}$, giving $\sqrt{KT\log K/2}$ for $K$ arms and $d\sqrt{T}$-type bounds for linear bandits.

**Theorem (information-theoretic analysis of Thompson sampling).** Consider a Bayesian sequential decision problem with a finite action set $\mathcal{A}$, observations $Y_{t, a}$ and rewards $R(Y_{t, a}) \in [0, 1]$, with an optimal action $A^*$ that is a random variable under the prior. For a policy playing $A_t$, define the information ratio

$$
\Gamma_t = \frac{\bigl( \mathbb{E}_t[ R(Y_{t, A^*}) - R(Y_{t, A_t}) ] \bigr)^2}{I_t\bigl( A^*; (A_t, Y_{t, A_t}) \bigr)},
$$

where $\mathbb{E}_t$ and $I_t$ are conditional on the history, with the conventions $0/0 = 0$ and $c/0 = +\infty$ for $c > 0$; so a round in which the policy is certain to play an optimal action, for instance when $A^*$ is known a priori, has $\Gamma_t = 0$, while positive expected regret with zero information gain gives $\Gamma_t = +\infty$. If $\Gamma_t \le \Gamma$ almost surely for all $t \le T$, then the Bayesian regret satisfies

$$
\mathbb{E}\Bigl[ \sum_{t=1}^{T} R(Y_{t, A^*}) - R(Y_{t, A_t}) \Bigr] \le \sqrt{\Gamma \, H(A^*) \, T},
$$

where $H(A^*) \le \log |\mathcal{A}|$ is the entropy of the optimal action. For Thompson sampling, $\Gamma_t \le |\mathcal{A}|/2$ in the $K$-armed bandit; $\Gamma_t \le 1/2$ under full information; and $\Gamma_t \le d/2$ for linear bandits whose mean reward is $\langle a, \theta \rangle$ with $\mathcal{A} \subset \mathbb{R}^d$. Hence Thompson sampling has Bayesian regret at most $\sqrt{\tfrac12 |\mathcal{A}| \log |\mathcal{A}| \, T}$ and $\sqrt{\tfrac12 d \log |\mathcal{A}| \, T}$ respectively.

## Expansion

By Cauchy–Schwarz, the regret is at most $\sqrt{\Gamma T \sum_t \mathbb{E}\, I_t(A^*; (A_t, Y_{t,A_t}))}$, and the chain rule of mutual information bounds the sum of information gains by $H(A^*)$. The bounds on $\Gamma_t$ for Thompson sampling use the probability-matching property $P_t(A_t = a) = P_t(A^* = a)$, which expresses the expected regret and the information gain through the same matrix of conditional means, and a trace-versus-Frobenius norm inequality (rank $d$ in the linear case). Pages needed: the information ratio, the chain rule and entropy bound, probability matching, and the matrix inequalities for the three settings.

## Depends on

- [The DEC of the convex hull is bounded by the information ratio](../../decision-estimation-coefficient/dec-bounded-by-information-ratio.md)

## Proof depends on

- [The DEC of the convex hull is bounded by the information ratio](../../decision-estimation-coefficient/dec-bounded-by-information-ratio.md)

## Sources

- D. Russo and B. Van Roy, *An information-theoretic analysis of Thompson sampling*, Journal of Machine Learning Research 17(68), 1-30, 2016, Propositions 1, 3, 4 and 5. [jmlr.org](https://jmlr.org/papers/v17/14-087.html)
