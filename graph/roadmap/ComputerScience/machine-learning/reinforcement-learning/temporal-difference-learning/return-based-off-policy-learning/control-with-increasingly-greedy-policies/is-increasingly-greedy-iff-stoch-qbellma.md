# Increasingly greedy sequences in Bellman form

Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$, real rewards $r(x, a)$ and real transition values
$P(x' \mid x, a)$, and let $\gamma > 0$. A sequence $(\pi_k)_{k \ge 0}$ of stochastic policies is
increasingly greedy with respect to a sequence $(Q_k)_{k \ge 0}$ of Q-functions if and only if
$T^{\pi_{k+1}} Q_{k+1} \ge T^{\pi_k} Q_{k+1}$ at every pair for every $k \ge 0$, where
$T^\pi Q = r + \gamma P^\pi Q$ is the Bellman operator of $\pi$ (`stochQBellman`).

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, Appendix B (p. 10), which checks the property for greedy policies in this form: "$\mathcal{T}^{\pi_{k+1}} Q_{k+1} = \mathcal{T} Q_{k+1} \ge \mathcal{T}^\pi Q_{k+1}$ for any $\pi$". The source does not state the equivalence.
