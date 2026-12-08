# Policy evaluated by V-trace

Let $X$ and $A$ be finite sets of states and actions, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be [stochastic policies](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) and let $\bar\rho \ge 0$ be a real truncation level. At a state $x$ with $\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid x), \pi(b \mid x)\bigr) > 0$, the policy $\pi_{\bar\rho}$ is given by

$$\pi_{\bar\rho}(a \mid x) = \frac{\min\bigl(\bar\rho\mu(a \mid x), \pi(a \mid x)\bigr)}{\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid x), \pi(b \mid x)\bigr)} \qquad (a \in A).$$

## Remarks

*The source.* Espeholt and coauthors write: "In a tabular case, where functions can be perfectly represented, the fixed point of this update (i.e., when $V(x_s) = v_s$ for all states), characterised by $\delta_t V$ being equal to zero in expectation (under $\mu$), is the value function $V^{\pi_{\bar\rho}}$ of some policy $\pi_{\bar\rho}$, defined by $\pi_{\bar\rho}(a|x) \overset{\mathrm{def}}{=} \frac{\min(\bar\rho\mu(a|x), \pi(a|x))}{\sum_{b \in A} \min(\bar\rho\mu(b|x), \pi(b|x))}$, (3) (see the analysis in Appendix A). So when $\bar\rho$ is infinite (i.e. no truncation of $\rho_t$), then this is the value function $V^\pi$ of the target policy. However if we choose a truncation level $\bar\rho < \infty$, our fixed point is the value function $V^{\pi_{\bar\rho}}$ of a policy $\pi_{\bar\rho}$ which is somewhere between $\mu$ and $\pi$. At the limit when $\bar\rho$ is close to zero, we obtain the value function of the behaviour policy $V^\mu$." (Section 4.1, pp. 1409–1410). The same definition is equation (2) of the supplementary material (Appendix A.1, Theorem 1). The source writes the quotient with no condition on its denominator; the statement gives $\pi_{\bar\rho}$ at the states where the denominator is positive.

## Depends on

- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

None.

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3.
