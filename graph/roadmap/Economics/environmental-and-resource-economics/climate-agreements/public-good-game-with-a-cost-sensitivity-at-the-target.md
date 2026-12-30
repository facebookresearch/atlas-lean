# Public good game with a cost sensitivity at the target

There are $n\ge1$ players. Player $i$ has a target $q_i^\star\in\mathbb R$; let $Q^\star=\sum_iq_i^\star$. If the players contribute $q=(q_1,\dots,q_n)\in\mathbb R^n$ with total $Q=\sum_iq_i$, the payoff of player $i$ is $f_i(Q)-c_i(q)$. Here the benefit $f_i:\mathbb R\to\mathbb R$ is differentiable and concave with $f_i'(Q^\star)\ge0$, and the cost $c_i:\mathbb R^n\to\mathbb R$ is any function.

For a group $G$ of players, possibly empty, write $q_G=\sum_{i\in G}q_i$ and $c_G=\sum_{i\in G}c_i$, and let $\beta_G=\sum_{i\in G}f_i'(Q^\star)$ be the [marginal benefit of the group at the target](group-marginal-benefit.md). A real number $\gamma^\star>0$ is a *cost sensitivity at the target* if for every group $G$ the following holds:

1. If $\ell\in\mathbb R^n$ has the total $Q^\star$ and $q_i=\ell_i$ for all $i\notin G$, then $c_G(\ell)-c_G(q)\le\gamma^\star(\ell_G-q_G)$.
2. If $\ell,\ell'\in\mathbb R^n$ both have the total $Q^\star$ and $\ell'_G\ge\ell_G$, then $c_G(\ell')-c_G(\ell)\ge\gamma^\star(\ell'_G-\ell_G)$.

So a group that contributes less saves at most $\gamma^\star$ for each unit, a group that contributes more pays at least $\gamma^\star$ for each unit, and a shift of contributions to the group with the total fixed costs the group at least $\gamma^\star$ for each unit.

The target gives *no incentive to contribute more* if $\beta_G\le\gamma^\star$ for every group $G$ of fewer than $n$ players.

## Depends on

- [Marginal benefit of a group at the target](group-marginal-benefit.md)

## Related topics

- [Repeated public good game of Heitzig, Lessmann and Zou](repeated-public-good-game.md): there the cost of a player depends on its own and the total contribution, the conditions on the costs hold for each player at every total contribution, and the cost is $0$ if the total is not positive. Together these conditions force the cost sensitivity to be $0$. Here the conditions are imposed only at the target, for groups, and nothing is required of the costs at a total of $0$.
- [Cost shares with a fixed price for traded contributions](cost-shares-with-a-fixed-price-for-traded-contributions.md), for games that satisfy the conditions

## Expansion

Compare the conditions with properties (i) and (ii) of the framework of the cited article and with its condition on the targets.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, *Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games*, *Proceedings of the National Academy of Sciences* **108** (2011), no. 38, 15739–15744, <https://doi.org/10.1073/pnas.1106265108>, *Framework*, *The Public Good Game*, for the game and for a cost sensitivity.
- The definition is introduced here, as a corrected form of the conditions of the article on the costs.
