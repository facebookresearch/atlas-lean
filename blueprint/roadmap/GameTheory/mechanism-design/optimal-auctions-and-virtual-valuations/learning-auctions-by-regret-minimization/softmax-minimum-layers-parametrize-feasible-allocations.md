# Softmax-minimum layers parametrize feasible allocations

For unit-demand bidders, the allocation layer $\varphi^{DS}(s, s')$ of [the learned auctions](auction-design-as-regret-constrained-learning.md) normalizes two score matrices by softmax, one along the bidders of each item and one along the items of each bidder (each with a dummy entry for no allocation), and takes the entrywise minimum. Here an allocation $z \in [0,1]^{nm}$ is *doubly stochastic* if $\sum_j z_{ij} \le 1$ for every bidder $i$ and $\sum_i z_{ij} \le 1$ for every item $j$, and an allocation $z \in [0,1]^{n2^m}$ over bundles is *combinatorially feasible* if $\sum_i \sum_{S \ni j} z_{i,S} \le 1$ for every item $j$ and $\sum_S z_{i,S} \le 1$ for every bidder $i$. Then $\varphi^{DS}(s, s')$ is doubly stochastic for all scores. Similarly, the combinatorial layer $\varphi^{CF}$, the minimum of a bidder-wise softmax over bundles and item-wise softmaxes, always yields a combinatorially feasible allocation.

## Depends on

- [Auction design as regret-constrained learning](auction-design-as-regret-constrained-learning.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Lemma 1 (p. 1709) also claims: "For any doubly stochastic allocation $z \in [0, 1]^{nm}$, $\exists\, s, s' \in \mathbb{R}^{nm}$, for which $z = \varphi^{DS}(s, s')$" (and Lemma 2 states the analogous attainment claim for $\varphi^{CF}$). Because every softmax entry is strictly positive, every entry of $\varphi^{DS}(s, s')$ and $\varphi^{CF}$ is strictly positive, so no allocation with a zero entry is attained for finite scores.

## Sources

- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1706–1715, Section 3, Lemmas 1–2 (pp. 1709–1710).
