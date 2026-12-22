# A statewise condition for an increasingly greedy sequence

Let $M$ be a Markov decision
process with finitely many states $S$ and actions $A$ and nonnegative transition values
$P(x' \mid x, a)$, let $(\pi_k)_{k \ge 0}$ be stochastic policies and $(Q_k)_{k \ge 0}$
Q-functions, and write $(\mathbb{E}_\pi Q)(y) = \sum_{b \in A} \pi(b \mid y)\, Q(y, b)$ for the
average of $Q(y, \cdot)$ under $\pi(\cdot \mid y)$. If
$(\mathbb{E}_{\pi_{k+1}} Q_{k+1})(y) \ge (\mathbb{E}_{\pi_k} Q_{k+1})(y)$ for every $k \ge 0$ and
every state $y$, then $(\pi_k)$ is increasingly greedy with respect to $(Q_k)$.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, Appendix B (p. 10), whose proof of Lemma 2 compares, at each next state $y$, the averages of $Q_{k+1}(y, \cdot)$ under the two policies. The source does not state the condition.
