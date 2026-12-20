# Policy evaluated by V-trace

Let $X$ be a set of states and $A$ a finite set of actions, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be [stochastic policies](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) and let $\bar\rho \ge 0$ be a real truncation level. At a state $x$ with $\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid x), \pi(b \mid x)\bigr) > 0$, the policy $\pi_{\bar\rho}$ is given by

$$\pi_{\bar\rho}(a \mid x) = \frac{\min\bigl(\bar\rho\mu(a \mid x), \pi(a \mid x)\bigr)}{\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid x), \pi(b \mid x)\bigr)}$$

for $a \in A$.

## Remarks

The source's claims beyond the statement above. Theorem 2 of the supplementary material (Appendix A.2) assumes a tabular representation, with finite state and action spaces. Espeholt et al., arXiv:1802.01561v3, §4.1, around (3): in the tabular setting, where every function is represented exactly, the fixed point of the update ($V(x_s) = v_s$ at every state), characterised by $\delta_t V$ having zero expectation under $\mu$, is the value function $V^{\pi_{\bar\rho}}$ of the policy $\pi_{\bar\rho}(a|x) \overset{\mathrm{def}}{=} \frac{\min(\bar\rho\mu(a|x), \pi(a|x))}{\sum_{b \in A} \min(\bar\rho\mu(b|x), \pi(b|x))}$, (3), with the analysis in Appendix A. With $\bar\rho$ infinite, so that $\rho_t$ is never truncated, this is the target policy's value function $V^\pi$. With a finite truncation level $\bar\rho$, the fixed point is the value function of a policy $\pi_{\bar\rho}$ lying between $\mu$ and $\pi$, and as $\bar\rho$ approaches zero it becomes the behaviour policy's value function $V^\mu$.

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3: Section 4.1, equation (3) (p. 1409); supplementary material, Appendix A.1, equation (2), and Appendix A.2, Theorem 2.
