# Covering number bounds for RegretNet

For RegretNet, the architecture of [the learned auctions](auction-design-as-regret-constrained-learning.md) with $R$ hidden layers of $K$ nodes, $d_a$ allocation and $d_p$ payment parameters and parameter vector with $\|w\|_1 \le W$, the term $\Delta_L$ of [the generalization bound](revenue-and-regret-generalize-from-samples.md) satisfies

$$
\Delta_L \le O\Big( \sqrt{R(d_a + d_p) \log(L W \max\{K, mn\}) / L} \Big)
$$

for additive and for unit-demand valuations, and the same bound with $\max\{K, n 2^m\}$ in place of $\max\{K, mn\}$ for combinatorial valuations. In particular $\Delta_L \to 0$ as $L \to \infty$.

## Depends on

- [Auction design as regret-constrained learning](auction-design-as-regret-constrained-learning.md)
- [Revenue and regret generalize from samples](revenue-and-regret-generalize-from-samples.md)

## Proof depends on

- [Softmax-minimum layers parametrize feasible allocations](softmax-minimum-layers-parametrize-feasible-allocations.md)

## Sources

- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1706–1715, Section 3, Theorem 2 (p. 1710); proof in the paper's appendix.
