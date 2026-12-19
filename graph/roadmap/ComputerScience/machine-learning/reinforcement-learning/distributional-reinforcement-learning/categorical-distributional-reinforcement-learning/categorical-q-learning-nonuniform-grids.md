# Categorical Q-learning on nonuniform grids

Consider [Sample-based categorical Q-learning converges on a uniform grid](categorical-q-learning-uniform-grid.md) with one change: the fixed grid $z_1<\cdots<z_K$ has two gaps $z_{i+1}-z_i$ of different lengths, so $K\ge 3$. Keep the same mixture update, sampling, step sizes, support bounds and unique optimal policy. The claim is that the conclusion still holds: almost surely $\bar\ell_2(\eta_t,\eta^*_{\mathcal C})\to 0$, where $\eta^*_{\mathcal C}$ is the unique fixed point of $\Pi_{\mathcal C}\mathcal T^{\pi^*}$ for this grid, and every greedy policy for $\eta^*_{\mathcal C}$ equals $\pi^*$.

## Depends on

- [Sample-based categorical Q-learning converges on a uniform grid](categorical-q-learning-uniform-grid.md)
- [Sample-based categorical evaluation and Q-learning with mixture updates](categorical-evaluation-with-mixture-updates.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [Mean](../mean.md)
- [The optimal action value is the unique fixed point of the Q-function optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/optimal-action-value-fixed-point.md)
- [Categorical projection onto a fixed grid](categorical-projection.md)
- [Distributional Bellman operator](../return-distributions-and-policy-evaluation/distributional-bellman-operator.md)
- [Cramér distance](cramer-distance.md)
- [The projected categorical operator is a √γ-contraction with a unique fixed point](projected-categorical-operator-fixed-point.md)
- [Greedy policies for a return-distribution function](../distributional-control/greedy-policies-for-return-distributions.md)
- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

## Proof depends on

None.

## Expansion

Find a settling source or a checked proof for convergence in the supremum Cramér metric to the projected fixed point of the optimal policy when the spacings are unequal, including the identification of the limit's greedy policy.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, PMLR 84, 29–37, [§3.1 and §4.3.2, Theorem 2](https://proceedings.mlr.press/v84/rowland18a/rowland18a.pdf) for the equally spaced setting. The [supplement, §7, Proposition 6](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf) describes the projection using possibly asymmetric hat functions, not a separate convergence theorem for nonuniform grids.
