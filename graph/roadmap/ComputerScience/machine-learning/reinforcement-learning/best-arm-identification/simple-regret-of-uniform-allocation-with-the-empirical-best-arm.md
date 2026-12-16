# Simple regret of uniform allocation with the empirical best arm

Let $K \ge 2$ arms have reward distributions over $[0, 1]$, as for the [simple regret](simple-regret-of-a-forecaster.md),
with gaps $\Delta_i$. Consider the forecaster that pulls the arms in turn, cyclically (the
[cyclic exploration policy](uniform-policy.md)), and at each round $n \ge K$ recommends an arm whose first
$\lfloor n/K \rfloor$ rewards, those it received up to round $K \lfloor n/K \rfloor$, have the largest mean, under any rule
for ties. Then its simple regret satisfies

$$
\mathbb{E} r_n \le \sum_{i : \Delta_i > 0} \Delta_i\, e^{-\Delta_i^2 \lfloor n/K \rfloor} \qquad \text{for all } n \ge K,
$$

and, when some arm has $\Delta_i > 0$ and $\Delta = \min_{i : \Delta_i > 0} \Delta_i$, for all $\eta \in (0, 1)$ and all
$n \ge K$ with $\lfloor n/K \rfloor \ge \ln K / (\eta^2 \Delta^2)$,

$$
\mathbb{E} r_n \le \Big(\max_{i = 1, \dots, K} \Delta_i\Big) \exp\Big(-\frac{(1 - \eta)^2}{2} \Big\lfloor \frac{n}{K} \Big\rfloor \Delta^2\Big).
$$

## Depends on

- [Simple regret of a forecaster](simple-regret-of-a-forecaster.md)
- [Cyclic exploration policy](uniform-policy.md)
- [Reward-stack model of a stochastic bandit](../multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Hoeffding's inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)
- [McDiarmid's inequality, upper tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md)

The source proves the first bound with Hoeffding's inequality and the second with the method of bounded differences
(p. 14, and Appendix A.1, p. 31).

## Sources

- S. Bubeck, R. Munos and G. Stoltz, "Pure exploration in finitely-armed and continuous-armed bandits", *Theoretical Computer Science* 412(19) (2011), 1832–1852; the version read is arXiv:0802.2655v6, whose numbering and pages are used here, <https://arxiv.org/abs/0802.2655v6>: Section 4, the uniform allocation of Figure 2 (p. 11), the empirical best arm of Figure 3 (p. 12), and Section 4.1, the recommendation at round $K \lfloor n/K \rfloor$ and Proposition 1 (p. 13), with its proof (p. 14) and Appendix A.1 (p. 31). Proposition 1 states its second bound for all $\eta \in (0, 1)$ without a condition on the gaps; its minimal gap $\Delta$ is defined only when some arm has a positive gap, so the page states that bound in that case. It also states that bound for $n \ge \max\{K, K \ln K / (\eta^2 \Delta^2)\}$, while its proof needs $\lfloor n/K \rfloor \ge \ln K / (\eta^2 \Delta^2)$ (Appendix A.1, p. 32), a stronger condition, which the page assumes.
