# U-value of a node

Let $\nu_1 > 0$ and $0 < \rho < 1$, let $(H_t, I_t)$, $t \ge 1$, be a sequence of nodes $(h, i)$, $h \ge 0$ and
$1 \le i \le 2^h$, of the infinite binary tree of a [tree of coverings](../trees-of-coverings/tree-of-coverings.md), and
$Y_t \in [0, 1]$, $t \ge 1$, a sequence of rewards, with the [numbers of plays](number-of-plays-below-a-node.md)
$T_{h,i}(n)$ and the [average rewards](average-reward-below-a-node.md) $\hat\mu_{h,i}(n)$ below the nodes. The *U-value*
of a node $(h, i)$ at the end of round $n \ge 0$ is the element of $\mathbb R \cup \{+\infty\}$

$$
U_{h,i}(n) = \hat\mu_{h,i}(n) + \Big(\frac{2 \log n}{T_{h,i}(n)}\Big)^{1/2} + \nu_1 \rho^h
  \quad \text{if } T_{h,i}(n) \ge 1, \qquad U_{h,i}(n) = +\infty \quad \text{otherwise},
$$

where $\log$ is the natural logarithm, which is defined at $n$ as $T_{h,i}(n) \ge 1$ forces $n \ge 1$, and the power
$1/2$ and $\rho^h$ are real powers.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, equation (3).

## Depends on

- [Tree of coverings](../trees-of-coverings/tree-of-coverings.md)
- [Number of plays below a node](number-of-plays-below-a-node.md)
- [Average reward below a node](average-reward-below-a-node.md)
- [Real power of a real number](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
