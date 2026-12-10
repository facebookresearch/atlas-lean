# Policy evaluated by V-trace

Let $X$ be a set of states and $A$ a finite set of actions, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be [stochastic policies](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) and let $\bar\rho \ge 0$ be a real truncation level. At a state $x$ with $\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid x), \pi(b \mid x)\bigr) > 0$, the policy $\pi_{\bar\rho}$ is given by

$$\pi_{\bar\rho}(a \mid x) = \frac{\min\bigl(\bar\rho\mu(a \mid x), \pi(a \mid x)\bigr)}{\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid x), \pi(b \mid x)\bigr)}$$

for $a \in A$.

## Remarks

The source's claims beyond the statement above. The supplementary material, Appendix A.2, Theorem 2: "Assume a tabular representation, i.e. the state and action spaces are finite."

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3: Section 4.1, equation (3) (p. 1409); supplementary material, Appendix A.1, equation (2), and Appendix A.2, Theorem 2.
