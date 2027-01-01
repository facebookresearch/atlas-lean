# Posterior information ratio

Let $\mathcal A$ be a finite nonempty action set and let $\mathcal Y$ be a nonempty Borel subset of a finite-dimensional Euclidean space. On a probability space with probability law $\mathbb P$, draw a random outcome law $p^*$ on $\mathcal Y^{\mathcal A}$ from a prior. Conditional on $p^*$, the vectors $Y_t=(Y_{t,a})_{a\in\mathcal A}$ for integers $t\ge 1$ are independent with common law $p^*$. Let $R:\mathcal Y\to\mathbb R$ be a bounded measurable reward function with $\sup R-\inf R\le 1$. Define $A^*$ to maximize $\mathbb E[R(Y_{t,a})\mid p^*]$ over $a\in\mathcal A$, breaking ties by a fixed order. The conditional laws are stationary, so this benchmark does not depend on $t$.

In round $t$, the policy chooses $A_t\in\mathcal A$ and observes $Y_{t,A_t}$. Put $Z_t=(A_t,Y_{t,A_t})$ and $\mathcal F_t=\sigma(Z_1,\ldots,Z_{t-1})$, with $\mathcal F_1$ trivial. The action is a measurable function of history and fresh randomization independent of the model, all outcomes, and all other rounds' randomization. Thus, under the posterior given $\mathcal F_t$, $A_t$ is jointly independent of $(A^*,Y_t)$. Write $\mathbb P_t$ and $\mathbb E_t$ for posterior probability and expectation. Thompson sampling uses this randomization to match the posterior probabilities: $\mathbb P_t(A_t=a)=\mathbb P_t(A^*=a)$ for each $a\in\mathcal A$.

For a probability vector $q=(q_a)_{a\in\mathcal A}$, set $h(q)=-\sum_{a\in\mathcal A}q_a\log q_a$, using natural logarithms and $0\log 0=0$. Write $q_t=(\mathbb P(A^*=a\mid\mathcal F_t))_{a\in\mathcal A}$ and $q_{t+1}=(\mathbb P(A^*=a\mid\mathcal F_{t+1}))_{a\in\mathcal A}$. The posterior expected reward gap $\delta_t$ and posterior information gain $g_t$ are

$$
\delta_t=\mathbb E_t[R(Y_{t,A^*})-R(Y_{t,A_t})],\qquad g_t=I_t(A^*;Z_t)=h(q_t)-\mathbb E_t[h(q_{t+1})].
$$

Thus $I_t$ is mutual information evaluated under the posterior law at the realized history, not yet averaged over histories. Both $\delta_t$ and $g_t$ are nonnegative almost surely: conditional on the model, the benchmark maximizes mean reward, and the entropy reduction is nonnegative by concavity of entropy.

**Definition.** The posterior information ratio in round $t$ is $\Gamma_t=\delta_t^2/g_t$ when $g_t>0$. It is $0$ when $\delta_t=g_t=0$ and $+\infty$ when $\delta_t>0$ and $g_t=0$.

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §2, pp. 6–7 (model and randomized policies); §3.1, p. 10 (posterior notation); §4, p. 11 (probability matching); §5, p. 12 (information ratio). [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
