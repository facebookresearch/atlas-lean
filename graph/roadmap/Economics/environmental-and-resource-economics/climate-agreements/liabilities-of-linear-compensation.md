# Liabilities of linear compensation

For a compensation factor $\alpha$, the liabilities are defined recursively on public histories
of contribution profiles, newest first. At the start of the first period the liability of player
$i$ is its target $q_i^\star$. After a period with liabilities $\ell$ and contributions $q$,
let $d_i=\max\{\ell_i-q_i,0\}$ and let $\bar d$ be the mean of these shortfalls
(see [Mean shortfall](mean-shortfall.md)). The player's next liability is
$q_i^\star+\alpha(d_i-\bar d)$. The recursion is written for every real $\alpha$.

## Remarks

The source's claims beyond the statement above. Heitzig, Lessmann and Zou (Results, Eq. 4 and
the preceding paragraph) describe a redistribution: after any history, the liabilities still
sum to the total target $Q^\star$. When players contribute those liabilities, only the division
of the total between players can change with past shortfalls.

## Sources

- introduced here, for the liabilities of Heitzig, Lessmann and Zou (J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci. USA 108 (2011) 15739–15744, *Results*, *The Strategy of Linear Compensation (LinC)*, Eq. 4), which are stated there for a positive compensation factor $\alpha$.
