# n-step V-trace target

Let $X$ and $A$ be sets of states and actions, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be stationary [stochastic policies](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) whose action distributions at each state have finite support, let $0 \le \gamma < 1$, let $\bar\rho \ge \bar c \ge 0$ be real truncation levels, let $V : X \to \mathbb{R}$ be a value approximation and let $n \ge 1$ be an integer. Consider a trajectory $(x_t, a_t, r_t)_{t=s}^{t=s+n}$ of states $x_t \in X$, actions $a_t \in A$ and real rewards $r_t$, with $\mu(a_t \mid x_t) > 0$ for $s \le t < s + n$. The $n$-step V-trace target for $V(x_s)$ is

$$v_s = V(x_s) + \sum_{t=s}^{s+n-1} \gamma^{t-s} \Bigl(\prod_{i=s}^{t-1} c_i\Bigr) \delta_t V,$$

where $\delta_t V = \rho_t \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr)$ is a temporal difference for $V$, and

$$\rho_t = \min\Bigl(\bar\rho, \frac{\pi(a_t \mid x_t)}{\mu(a_t \mid x_t)}\Bigr), \qquad c_i = \min\Bigl(\bar c, \frac{\pi(a_i \mid x_i)}{\mu(a_i \mid x_i)}\Bigr)$$

are truncated importance sampling weights, with $\prod_{i=s}^{t-1} c_i = 1$ for $t = s$.

## Remarks

The source's claims beyond the statement above. Espeholt and coauthors, Section 4.1 (p. 1409), consider a trajectory $(x_t, a_t, r_t)_{t=s}^{t=s+n}$ that the actor generates by following some policy $\mu$. Theorem 2 of the supplementary material (Appendix A.2) assumes a tabular representation, with finite state and action spaces.

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3: Section 4.1, equation (1) (p. 1409); supplementary material, Appendix A.2, Theorem 2.
