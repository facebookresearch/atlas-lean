# Repeated public good game of Heitzig, Lessmann and Zou

There are finitely many players $i=1,\ldots,n$. In each period $t=1,2,\ldots$, each player chooses
a real contribution $q_i(t)$.
The contributions become public after the period. Write $Q(t)=\sum_i q_i(t)$.
When player $i$ contributes $q$ and the total contribution is $Q$, its benefit is $f_i(Q)$
and its cost is $c_i(q,Q)$. The benefit functions
$f_i$ and the total cost function $g$ are twice differentiable, $f_i(0)=g(0)=0$, $f_i'>0$,
$f_i''\le 0$, $g'>0$ and $g''>0$. The cost sensitivity $\gamma$ bounds how costs respond to
contributions. For every player $i$, all real $q,Q$ and every $x>0$,

$$
c_i(q,Q)-c_i(q-x,Q-x)\le x\gamma(Q),\qquad
c_i(q+x,Q)-c_i(q,Q)\ge x\gamma(Q).
$$

Also $c_i(q,Q)=0$ for $Q\le 0$. The players
discount future payoffs with a common factor $\delta$ with $0\lt \delta<1$, and they have agreed on
individual targets $q_i^\star$ whose total is the target total contribution $Q^\star$.
The empty player set is allowed, with target total $0$. Cost sharing and optimality of the
target are not assumptions of this definition.

## Remarks

The source's claims beyond the statement above. In the emissions example of Heitzig, Lessmann and
Zou (Framework, The Public Good Game), a player's contribution is its reduction in net emissions
relative to a reference scenario, accounting for permits bought and sold. In the same section, the
players cannot make binding agreements.

## Sources

- introduced here, for the repeated public good game of Heitzig, Lessmann and Zou (J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci. USA 108 (2011) 15739–15744, *Framework*, *The Public Good Game*, with its first footnote, and Table 1), which is stated there with $g\ge 0$, $g'\ge 0$ and $g''\ge 0$, with $\delta>0$ a lower bound on the players' discounting (each prefers one payoff unit in period $t+1$ to $\delta$ payoff units in period $t$), with the total cost $g(Q)$ shared among the players, with $Q^\star$ the total contribution that maximizes the total payoff, and with targets that give no group of players an incentive to contribute more than its joint target.
