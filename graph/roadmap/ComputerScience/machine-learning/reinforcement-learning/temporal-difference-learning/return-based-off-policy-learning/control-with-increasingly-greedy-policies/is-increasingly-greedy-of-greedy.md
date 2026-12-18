# Greedy policies form an increasingly greedy sequence

Let $M$ be a Markov decision process
with finitely many states $S$, a finite nonempty set of actions $A$ and nonnegative transition
values $P(x' \mid x, a)$, let $(Q_k)_{k \ge 0}$ be Q-functions and $(\pi_k)_{k \ge 0}$ stochastic
policies such that, for every $k \ge 1$ and every state $x$, $\pi_k(\cdot \mid x)$ is supported
on the actions maximizing $Q_k(x, \cdot)$. Then $(\pi_k)$ is increasingly greedy with respect to
$(Q_k)$; the policy $\pi_0$ is arbitrary.

In Lean, "supported on the actions maximizing $Q_k(x, \cdot)$" reads:
`Q k (x, a) = qMax (Q k) x` whenever `(π k).prob x a ≠ 0`.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, Appendix B (p. 10): "It is obvious to see that this property holds if all policies $\pi_k$ are greedy w.r.t. $Q_k$." The source states this for transition probabilities, each $P(\cdot \mid x, a)$ a probability distribution (Section 1), with every $\pi_k$ greedy; the declaration assumes only nonnegative transition values and leaves $\pi_0$ arbitrary (derived here).
