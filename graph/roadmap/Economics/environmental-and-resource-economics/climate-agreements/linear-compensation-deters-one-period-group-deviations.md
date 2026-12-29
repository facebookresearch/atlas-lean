# Linear compensation deters one-period group deviations

This node records a claim of Heitzig, Lessmann and Zou that waits for a corrected model. It is not stated for the [Repeated public good game of Heitzig, Lessmann and Zou](repeated-public-good-game.md) as that page defines it: with at least one player, the cost conditions there force $\gamma^\star = 0$ and make every cost nonpositive (open issue #27764), so the bound below is undefined for that model.

**Goal.** In a nondegenerate model of the source's game (see Expansion), let the players apply linear compensation with compensation factor $\alpha$, with liabilities and mean shortfall as in the source, and write $\gamma^\star = \gamma(Q^\star) > 0$ and $\beta_G = \sum_{i \in G} f_i'(Q^\star)$. The source claims that if

$$
\alpha > \frac{n}{\gamma^\star \delta} \max_{G} \frac{\gamma^\star - \beta_G}{n - |G|},
$$

the maximum taken over groups $G$ of fewer than $n$ players, then no group of fewer than $n$ players profits from deviating from its liabilities for one period, whatever the current liabilities. The goal also includes the clause that if all players have the same benefit function and $\gamma^\star \le \sum_i f_i'(Q^\star)$, then $\alpha > 1/\delta$ suffices; the hypothesis $\gamma^\star \le \sum_i f_i'(Q^\star)$ is added on this page. The group of all $n$ players needs a separate argument, which is an open part of this node, not a claim stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion first adds a page for a nondegenerate model of the source's game: one whose cost conditions allow a cost sensitivity $\gamma^\star > 0$ at the target, and which keeps the source's condition that the targets give no group of players an incentive to contribute more than its joint target, so that contributing more than a liability does not pay. It then states the goal above for that model, linking that page and pages for the liabilities, linear compensation, $\beta_G$ and $\gamma^\star$ written for it, and settles the open part for the group of all $n$ players.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", *Proceedings of the National Academy of Sciences* 108(38):15739–15744, 2011, <https://doi.org/10.1073/pnas.1106265108>; authors' final draft as accepted for publication in PNAS on 25 July 2011, hosted by the authors' institute (article page = PDF page − 1): "Results", equations [2]–[5] and the one-period deviation argument, p. 4. The multi-period and renegotiation claims are not stated on this page.
