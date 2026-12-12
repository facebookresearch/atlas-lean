# Policy improvement by the limit policies of asymmetric REINFORCE

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a reward, let $\mu$ be a policy with support $Y$, a probability distribution on $Y$ with $\mu(y) > 0$ for every $y$, let $V^\pi = \mathbb{E}_{y \sim \pi}[r(y)]$ be the expected reward of a policy $\pi$, let $V < V^\mu$, and let $\mathcal{T}_V$ be the [limit-policy operator](asymmetric-reinforce-limit-operator.md) of asymmetric REINFORCE. Each iterate $(\mathcal{T}_V)^n \mu$ is defined, since its expected reward stays above $V$. Then:

1. $V^{\mathcal{T}_V \mu} \ge V^\mu$.
2. The sequence of expected rewards $V^{(\mathcal{T}_V)^n \mu}$ converges to some limit expected reward $V^\infty$. Let $Y^\infty = \{y \in Y : r(y) = V^\infty\}$. Then there is $c < 1$ such that $\sum_{y \notin Y^\infty} \bigl((\mathcal{T}_V)^n \mu\bigr)(y) \le c^n$ for every $n \ge 0$.
3. There exists $V_{0,\mu}$ such that, for every baseline $V' < V^\mu$ and every limit $V^\infty$ of the expected rewards $V^{(\mathcal{T}_{V'})^n \mu}$, the limit is optimal, that is $V^\infty = \max_{y \in Y} r(y)$, if and only if $V' < V_{0,\mu}$.

## Remarks

The source's claims beyond the statement above. Arnal and coauthors describe the iteration as "the repeated application of $\mathcal{T}_V$ in a policy improvement scheme, in which the behavior policy $\mu_{t+1}$ of each iteration is the limit policy $\mathcal{T}_V \mu_t$ of the previous iteration" (p. 5), and part 2 as "the mass of $(\mathcal{T}_V)^n \mu$ concentrates exponentially fast on $Y^\infty$" (Theorem 4.3, Section 4, pp. 5–6).

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
