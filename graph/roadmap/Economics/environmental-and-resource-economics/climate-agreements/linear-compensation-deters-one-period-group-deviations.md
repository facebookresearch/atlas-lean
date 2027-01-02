# Linear compensation deters one-period group deviations

Consider a [public good game with $n$ players, targets $q_i^\star$ and a cost sensitivity $\gamma^\star>0$ at the target](public-good-game-with-a-cost-sensitivity-at-the-target.md), in which the target gives no incentive to contribute more. The game is played in periods $t=1,2,\dots$, and later payoffs are discounted with the factor $\delta\in(0,1)$ for each period. Let $\alpha>0$, and let the liabilities of the players in each period be those of [linear compensation](liabilities-of-linear-compensation.md) with the factor $\alpha$: they start at the targets, and after a period with liabilities $\ell$ and contributions $q$ the next liabilities are $q_i^\star+\alpha(d_i-\bar d)$, where $d_i=\max\{\ell_i-q_i,0\}$ and $\bar d$ is the [mean shortfall](mean-shortfall.md).

Fix a period and a history before it, and let $\ell$ be the current liabilities. Let the members of a group $G$ contribute arbitrary amounts $q_i$, $i\in G$, in this period. All other players contribute their liabilities in this period, and all players contribute their liabilities in all later periods. Let $V_G(q)$ be the joint payoff of $G$ from this period on, discounted to this period, minus its joint payoff if the members of $G$ contribute their liabilities in this period, too. Put $x=\sum_{i\in G}(\ell_i-q_i)$ and $D=\sum_{i\in G}\max\{\ell_i-q_i,0\}$, and let $\beta_G$ be the [marginal benefit of the group at the target](group-marginal-benefit.md).

1. For every group $G$,

    $$
    V_G(q)\le(\gamma^\star-\beta_G)\,x-\delta\alpha\gamma^\star\,\frac{n-|G|}n\,D .
    $$

2. If

    $$
    \alpha>\frac n{\gamma^\star\delta}\max_G\frac{\gamma^\star-\beta_G}{n-|G|},
    $$

    where the maximum is over all groups $G$ of fewer than $n$ players, the empty group included, then $V_G(q)\le0$ for every group $G$ of fewer than $n$ players, and $V_G(q)<0$ if $D>0$. So no such group profits from a deviation in one period, whatever the current liabilities are.
3. If all players have the same benefit function and $\gamma^\star\le\sum_if_i'(Q^\star)$, then the bound in item 2 is $\alpha>1/\delta$.
4. If $\gamma^\star=\sum_if_i'(Q^\star)$, then $V_G(q)\le0$ also for the group $G$ of all $n$ players, for every $\alpha>0$.

## Depends on

- [Public good game with a cost sensitivity at the target](public-good-game-with-a-cost-sensitivity-at-the-target.md)
- [Liabilities of linear compensation](liabilities-of-linear-compensation.md); the recursion uses only the targets and the factor $\alpha$
- [Mean shortfall](mean-shortfall.md)
- [Marginal benefit of a group at the target](group-marginal-benefit.md)

## Proof depends on

- [Convex differentiable functions lie above their tangent lines](../../../Analysis/operator-theory/eigenvalue-inequalities/peierls-and-klein-inequalities/add-deriv-mul-sub-le-of-convex-on.md), for $-f_i$ at $Q^\star$
- The liabilities of every period have the total $Q^\star$; for the game of [Heitzig, Lessmann and Zou](repeated-public-good-game.md) this is `RepeatedPublicGoodGame.sum_liability` in the module `Domains.Economics.Externalities.LinearCompensation`, and the proof by induction is the same here

## Related results

- [Cost shares with a fixed price for traded contributions](cost-shares-with-a-fixed-price-for-traded-contributions.md), for games that satisfy the hypotheses
- [No sequence of group deviations from linear compensation is profitable](no-sequence-of-group-deviations-from-linear-compensation-is-profitable.md), for deviations in more than one period

## Remarks

The source's claims beyond the statement above. Heitzig, Lessmann and Zou claim the bound in item 2 for groups of fewer than $n$ players in their own game, and the simpler bound of item 3 for equal benefit functions. For the [game as defined on its page](repeated-public-good-game.md), with at least one player, the conditions on the costs force $\gamma^\star=0$ (open issue #27764), so the bound is undefined there. The hypothesis $\gamma^\star\le\sum_if_i'(Q^\star)$ in item 3 is added here.

## Expansion

Compare the bound and the hypotheses with equations [2]–[5] and the argument for one period in the cited article.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, *Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games*, *Proceedings of the National Academy of Sciences* **108** (2011), no. 38, 15739–15744, <https://doi.org/10.1073/pnas.1106265108>; in the authors' final draft as accepted for publication on 25 July 2011 (article page = PDF page − 1), *Results*, equations [2]–[5] and the one-period deviation argument, p. 4.
- The statement for the game defined here, item 4 and the proofs are derived here.
