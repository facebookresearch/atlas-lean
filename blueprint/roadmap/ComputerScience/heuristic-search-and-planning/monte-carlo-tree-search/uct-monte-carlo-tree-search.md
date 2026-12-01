# UCT Monte-Carlo tree search

Let $S$ be a set of states and $A$ a linearly ordered set of actions. A simulator gives each state $s$ a nonempty finite
set $A(s) \subseteq A$ of available actions and, for each $a \in A(s)$, a joint probability mass function of a next state
$s' \in S$ and a real reward $r$. Fix $C_p \ge 0$, a discount $\gamma \in \mathbb{R}$, a horizon $H \in \mathbb{N}$ and a
root state. UCT keeps, for every depth $d \in \mathbb{N}$, state $s$ and action $a$, a count $n_{d,s,a}$ and a total
return; the mean $\bar X_{d,s,a}$ is the total divided by the count ($0$ at count $0$), and
$t_{d,s} = \sum_{a \in A(s)} n_{d,s,a}$ is the number of visits of $s$ at depth $d$.

An episode with $k$ steps left at depth $d$ in state $s$, run on given statistics, returns $0$ and leaves the statistics
unchanged if $k = 0$. Otherwise it selects the least $a \in A(s)$ of maximal priority, where the priority of $a$ is
$+\infty$ if $n_{d,s,a} = 0$ and $\bar X_{d,s,a} + 2 C_p \sqrt{\ln t_{d,s} / n_{d,s,a}}$ otherwise. It draws $(s', r)$
from the simulator's law at $(s, a)$, afresh at each call, and runs an episode with $k - 1$ steps left at depth $d + 1$
in $s'$ on the same statistics, which returns $q'$ and updated statistics. It then returns $q = r + \gamma q'$ and those
statistics with $1$ added to the count and $q$ to the total at $(d, s, a)$.

UCT after $n$ episodes is the law of the statistics obtained by starting with no visits and running $n$ episodes with
$H$ steps left at depth $0$ from the root, each on the statistics the previous one returned.

## Remarks

Kocsis and Szepesvári plan in a finite-horizon MDP, which UCT accesses only through such a simulator. They assume that
the payoff at every node, the return of the path from it to the horizon, lies in $[0, 1]$, as when rewards in $[0, 1]$
are divided by the horizon. That every possible return of at most $H$ steps, from any state, lies in $[0, 1]$ is an
assumption of results about UCT, not part of its definition: under it, every table in the law after any number of
episodes has each total between $0$ and its count ([Episodes bounded Totals](episodes-bounded-totals.md)), so
every mean lies in $[0, 1]$ ([Mean mem](mean-mem.md)).

## Sources

- L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo planning*, ECML 2006, LNCS 4212, 282–293: rollout-based planning (Figure 1, with an update at every state and depth of the episode), UCB1 and its bias sequence (equations (1)–(2)), and UCT's selection rule with $c_{t,s} = 2 C_p \sqrt{\ln t / s}$ (Sections 2.2–2.3); payoffs, the cumulated rewards of the paths from a node (Section 2.3), assumed in $[0, 1]$ (Section 2.4), and Theorem 6, which scales rewards to $[0, 1]$ and whose proof divides them by the horizon $D$ so that cumulative rewards stay in $[0, 1]$. <https://sites.ualberta.ca/~szepesva/papers/ecml06.pdf>
