# On-policy V-trace targets are n-step Bellman targets

Let $X$, $A$, $\pi$, $\mu$, $\gamma$, $\bar\rho \ge \bar c \ge 0$, $V$, $n$ and the trajectory $(x_t, a_t, r_t)_{t=s}^{t=s+n}$ be as for the [n-step V-trace target](n-step-v-trace-target.md) $v_s$, with its weights $\rho_t$ and $c_i$. If $\pi = \mu$ and $\bar c \ge 1$, then all $c_i = 1$ and $\rho_t = 1$, and

$$v_s = V(x_s) + \sum_{t=s}^{s+n-1} \gamma^{t-s} \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) = \sum_{t=s}^{s+n-1} \gamma^{t-s} r_t + \gamma^n V(x_{s+n}),$$

the on-policy $n$-step Bellman target.

## Remarks

The source's claims beyond the statement above. Espeholt and coauthors note, after equation (2) in Section 4.1 (p. 1409), that in the on-policy case V-trace becomes the on-policy $n$-step Bellman update. Theorem 2 of the supplementary material (Appendix A.2) assumes a tabular representation, with finite state and action spaces.

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3: Section 4.1, equation (2) (p. 1409); supplementary material, Appendix A.2, Theorem 2.
