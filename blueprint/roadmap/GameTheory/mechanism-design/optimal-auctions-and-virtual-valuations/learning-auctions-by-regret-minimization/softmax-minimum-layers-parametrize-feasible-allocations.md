# Softmax-minimum layers parametrize feasible allocations

For unit-demand bidders, the allocation layer $\varphi^{DS}(s, s')$ of [the learned auctions](auction-design-as-regret-constrained-learning.md) normalizes two score matrices by softmax, one along the bidders of each item and one along the items of each bidder (each with a dummy entry for no allocation), and takes the entrywise minimum. Then $\varphi^{DS}(s, s')$ is doubly stochastic for all scores, and every doubly stochastic allocation $z \in [0, 1]^{nm}$ equals $\varphi^{DS}(s, s')$ for some scores. Similarly, the combinatorial layer $\varphi^{CF}$, the minimum of a bidder-wise softmax over bundles and item-wise softmaxes, always yields a combinatorially feasible allocation and attains every combinatorially feasible allocation.

## Depends on

- [Auction design as regret-constrained learning](auction-design-as-regret-constrained-learning.md)

## Proof depends on

None.

## Sources

- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1706–1715, Section 3, Lemmas 1–2 (pp. 1709–1710).
