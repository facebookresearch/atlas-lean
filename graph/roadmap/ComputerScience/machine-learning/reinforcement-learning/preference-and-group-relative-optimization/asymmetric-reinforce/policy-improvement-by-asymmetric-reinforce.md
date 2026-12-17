# Policy improvement by the limit policies of asymmetric REINFORCE

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a reward, let $\mu$ be a policy with support $Y$, a probability distribution on $Y$ with $\mu(y) > 0$ for every $y$, let $V^\pi = \mathbb{E}_{y \sim \pi}[r(y)]$ be the expected reward of a policy $\pi$, let $V < V^\mu$, and let $\mathcal{T}_V$ be the [limit-policy operator](asymmetric-reinforce-limit-operator.md) of asymmetric REINFORCE. Then:

1. $V^{\mathcal{T}_V \mu} \ge V^\mu$.
2. The sequence of expected rewards $V^{(\mathcal{T}_V)^n \mu}$ converges to some limit expected reward $V^\infty$. Let $Y^\infty = \{y \in Y : r(y) = V^\infty\}$. Then there is $c < 1$ such that $\sum_{y \notin Y^\infty} \bigl((\mathcal{T}_V)^n \mu\bigr)(y) \le c^n$ for every $n$.
3. There exists $V_{0,\mu}$ such that, for every baseline $V < V^\mu$, the limit expected reward $V^\infty$ is optimal, that is $V^\infty = \max_{y \in Y} r(y)$, if and only if $V < V_{0,\mu}$.

## Remarks

*The source.* Arnal and coauthors' Theorem 4.3 on policy improvement dynamics (Section 4, pp. 5–6; proof in Appendix A.2, pp. 22–23) takes a policy $\mu$ supported on $Y$ and $V < V^\mu$, and makes three claims. (1) A single application of AsymRE never lowers the expected reward: $V^{\mathcal{T}_V \mu} \ge V^\mu$. (2) The expected rewards $V^{(\mathcal{T}_V)^n \mu}$ tend to a limit $V^\infty$, and, with $Y^\infty \overset{\mathrm{def}}{=} \{y : r(y) = V^\infty\}$, the mass that $(\mathcal{T}_V)^n \mu$ leaves outside $Y^\infty$ decays geometrically, $\sum_{y \notin Y^\infty} ((\mathcal{T}_V)^n \mu)(y) \le c^n$ for some $c < 1$. (3) A threshold $V_{0,\mu}$ exists such that the limit reward is the optimum, $V^\infty = \max_{y \in Y} r(y)$, exactly when $V < V_{0,\mu}$. On p. 5 they describe the scheme as iterating $\mathcal{T}_V$ for policy improvement, each iteration's behavior policy $\mu_{t+1}$ being the previous iteration's limit policy $\mathcal{T}_V \mu_t$.

## Depends on

- [Limit-policy operator of asymmetric REINFORCE](asymmetric-reinforce-limit-operator.md)

## Proof depends on

- [Limit-policy operator of asymmetric REINFORCE](asymmetric-reinforce-limit-operator.md)

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
