# Strategies that keep total contributions at the optimum cannot be Pareto-improved

Consider the repeated public good game of the [linear compensation strategy](linear-compensation-strategy.md). There are players $i = 1, \dots, n$ and periods $t = 1, 2, \dots$. Period payoffs are $P_i(t) = f_i(Q(t)) - c_i(t)$, where $Q(t) = \sum_i q_i(t)$ is the total contribution. Assume that costs are fully shared, $\sum_i c_i(t) = g(Q(t))$, and that $Q^\star$ maximizes the total period payoff $f(Q) - g(Q)$, with $f = \sum_i f_i$. Fix a period $t_0$ and a history before it, and let all players value payoffs from $t_0$ on with common weights $w_r > 0$ ($r = 0, 1, \dots$): $U_i = \sum_{r \ge 0} w_r P_i(t_0 + r)$.

**Theorem.** Let $s$ be a strategy profile under which $Q(t) = Q^\star$ for every $t \ge t_0$, and let $\tilde s$ be any strategy profile from $t_0$ on. Assume that every series $\sum_r w_r P_i(t_0 + r)$ under $s$ and under $\tilde s$ converges absolutely. If $U_i(\tilde s) \ge U_i(s)$ for every player, then $U_i(\tilde s) = U_i(s)$ for every player. Equivalently, any profile that changes some player's payoff makes at least one player strictly worse off.

**Proof.** In each period, $\sum_i P_i(t) = f(Q(t)) - g(Q(t)) \le f(Q^\star) - g(Q^\star)$, with equality under $s$. Absolute convergence allows summing over players inside the series, so

$$
\sum_i U_i(\tilde s) = \sum_r w_r\big(f(\tilde Q(t_0 + r)) - g(\tilde Q(t_0 + r))\big) \le \sum_r w_r\big(f(Q^\star) - g(Q^\star)\big) = \sum_i U_i(s).
$$

If every $U_i(\tilde s) \ge U_i(s)$ and one inequality were strict, the left side would exceed the right.

Since this holds after every history, a strategy such as [linear compensation](linear-compensation-strategy.md), whose liabilities always sum to $Q^\star$, is Pareto-efficient in every subgame: it is strongly perfect. This is the source's argument for avoiding renegotiations. Its conclusion that the strategy is strongly renegotiation-proof also needs deterrence of deviations ([one-period group deviations](linear-compensation-deters-one-period-group-deviations.md) and [every sequence of group deviations](no-sequence-of-group-deviations-from-linear-compensation-is-profitable.md)), and is not restated here. The full-sharing hypothesis $\sum_i c_i = g(Q)$ is the cost model of the source, stated here explicitly.

## Depends on

- [Linear compensation strategy in repeated public good games](linear-compensation-strategy.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", *Proceedings of the National Academy of Sciences* 108(38):15739–15744, 2011, <https://doi.org/10.1073/pnas.1106265108>; authors' final draft as accepted for publication in PNAS on 25 July 2011, hosted by the authors' institute (article page = PDF page − 1): Framework (the public good game, cost sharing and the optimum [1]), pp. 2–3, and Results, "Avoiding renegotiations", p. 4.
