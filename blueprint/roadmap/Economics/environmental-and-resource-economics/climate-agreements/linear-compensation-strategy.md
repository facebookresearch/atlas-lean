# Linear compensation strategy in repeated public good games

In the repeated public good game of Heitzig, Lessmann and Zou there are finitely many players $i = 1, \dots, n$ and periods $t = 1, 2, \dots$. In each period every player chooses a contribution $q_i(t)$ (in the emissions game, the reduction of net emissions below a reference scenario, permits traded included), contributions become public after the period, and $Q(t) = \sum_i q_i(t)$. Player $i$'s benefit is $f_i(Q(t))$ and costs $c_i(t)$ depend on the contributions; formally $f_i$ and the total cost function $g$ are twice differentiable with $f_i(0) = g(0) = 0$, $f_i' > 0$, $f_i'' \le 0$, $g' > 0$, $g'' > 0$, and for each $Q$ there is a *cost sensitivity* $\gamma(Q)$ such that lowering $q_i$ and $Q$ by $x > 0$ lowers $c_i$ by at most $x\gamma(Q)$, raising $q_i$ by $x$ with $Q$ held fixed raises $c_i$ by at least $x\gamma(Q)$, and $c_i = 0$ when $Q \le 0$. Players discount with a common factor $\delta \in (0, 1)$, there are no binding agreements, and the players have agreed on the optimal total contribution $Q^\star$ and individual targets $q_i^\star$ with $\sum_i q_i^\star = Q^\star$. For a group $G$ of players write $\beta_G = \sum_{i \in G} f_i'(Q^\star)$ and $\gamma^\star = \gamma(Q^\star)$.

Three conventions here differ from the source. The source assumes $g' \ge 0$ and $g'' \ge 0$; this page assumes the strict inequalities. The source's $\delta > 0$ is a lower bound on the players' discounting (each prefers one payoff unit in period $t + 1$ to $\delta$ units in period $t$); this page uses a common discount factor $\delta \in (0, 1)$. The source calls the strategy LinC only for a compensation factor that satisfies its bound [5]; this page defines it for every $\alpha > 0$ and imposes that bound on the theorem pages. The theorem pages are stated under these conventions, not under the source's weaker ones, and each of them that needs the bound [5] takes it as a hypothesis.

**Definition.** Fix a compensation factor $\alpha > 0$. Liabilities $\ell_i(t)$ are defined by $\ell_i(1) = q_i^\star$ and, after each period $t$, by

$$
d_i(t) = \max\{\ell_i(t) - q_i(t),\, 0\}, \qquad \bar d(t) = \frac{1}{n}\sum_{i=1}^n d_i(t), \qquad \ell_i(t+1) = q_i^\star + \alpha\big(d_i(t) - \bar d(t)\big).
$$

A player who always contributes her current liability, $q_i(t) = \ell_i(t)$, applies the strategy of *linear compensation* (LinC).

Liabilities always sum to $Q^\star$, since the deviations of the shortfalls from their mean sum to zero. So when all players contribute their liabilities, total contributions stay at the target and only their distribution reacts to past shortfalls; excess contributions are not counted. When everybody complies, all shortfalls are zero and the targets are played forever.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", *Proceedings of the National Academy of Sciences* 108(38):15739–15744, 2011, <https://doi.org/10.1073/pnas.1106265108>; authors' final draft as accepted for publication in PNAS on 25 July 2011, hosted by the authors' institute (article page = PDF page − 1): Table 1, p. 2; "Framework" (the public good game, footnote 1 on $f_i$ and $g$, the cost sensitivity $\gamma$), pp. 2–3; "Results" (equations [2]–[5], the definition of LinC and the one-period deviation argument), p. 4.
