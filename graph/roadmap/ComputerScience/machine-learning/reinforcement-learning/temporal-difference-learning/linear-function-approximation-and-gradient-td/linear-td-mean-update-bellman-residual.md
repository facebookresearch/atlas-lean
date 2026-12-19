# Bellman residual identity for the mean linear TD update

**Lemma (Bhandari, Russo and Singal, §3, equation (3)).** Let a fixed policy $\mu$ on a finite state space $S$ induce a transition kernel $P(s'\mid s)$ with stationary distribution $\pi$. Let $R(s,s')$ be the reward for a transition from $s$ to $s'$, and let $\gamma$ be the discount factor. For features $\phi(s)\in\mathbb R^d$, let $\Phi$ have rows $\phi(s)^\top$, let $D$ be diagonal with entries $D_{ss}=\pi(s)$, and write $V_\theta=\Phi\theta$ for $\theta\in\mathbb R^d$. On functions $V:S\to\mathbb R$, the Bellman operator is

$$
(T_\mu V)(s)=\sum_{s'\in S}P(s'\mid s)\bigl(R(s,s')+\gamma V(s')\bigr).
$$

For $s$ drawn from $\pi$ and $s'$ drawn from $P(\cdot\mid s)$, the stationary mean TD(0) update direction satisfies

$$
\bar g(\theta):=\mathbb E\bigl[\bigl(R(s,s')+\gamma V_\theta(s')-V_\theta(s)\bigr)\phi(s)\bigr]
=\Phi^\top D\bigl(T_\mu V_\theta-V_\theta\bigr).
$$

Conditioning on $s$ gives the residual $(T_\mu V_\theta)(s)-V_\theta(s)$ inside the average against $\phi(s)$. Summing with weights $\pi(s)$ gives the matrix expression.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950–973, 2021. <https://doi.org/10.1287/opre.2020.2024>. [arXiv:1806.02450v2](https://arxiv.org/pdf/1806.02450v2), §2, p. 5 (Bellman operator), and §3, p. 7, equation (3) and its preceding derivation.
