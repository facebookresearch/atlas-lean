# Existence of memory-one partner strategies

This page concerns a given prisoner's dilemma with a given discount factor. It asks when some memory-one strategy is a partner strategy, and which single memory-one strategy decides this question.

**Setting.** In each round of a repeated game two players choose $C$ or $D$. Payoffs to player I are $R$ (mutual cooperation), $S$ (sucker), $T$ (temptation) and $P$ (mutual defection), with $T > R > P > S$ and $2R > T + S$. Let $v(t) = (v_{CC}(t), v_{CD}(t), v_{DC}(t), v_{DD}(t))$ be the probabilities that round $t$ ends in the outcomes $(CC, CD, DC, DD)$, where the first letter is player I's action. With continuation probability (discount factor) $\delta < 1$, the expected payoffs are $\pi_I = g_I \cdot v$ and $\pi_{II} = g_{II} \cdot v$, where $g_I = (R, S, T, P)$, $g_{II} = (R, T, S, P)$ and $v = (1 - \delta) \sum_{t \ge 0} \delta^t v(t)$ is the discounted mean distribution over the outcomes $(CC, CD, DC, DD)$. A **memory-one strategy** $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$ cooperates first with probability $p_0$ and afterwards with a probability depending only on the previous outcome. Here $p_{xy}$ is the probability to cooperate after a round in which the player played $x$ and the co-player played $y$. Grim $= (1, 0, 0, 0; 1)$ is the trigger strategy that cooperates first and then cooperates only after mutual cooperation. A strategy is **nice** if it is never the first to defect. A **partner strategy** is a nice strategy such that, whatever the co-player does, $\pi_I < R$ implies $\pi_{II} < R$ ([Partner strategy](partner-strategy.md)).

**Theorem.** A memory-one partner strategy exists if and only if Grim $= (1, 0, 0, 0; 1)$ is one, that is, if and only if $\delta > \frac{T - R}{T - P}$.

## Depends on

- [Is Strategy](../../../zero-determinant-strategies-in-iterated-games/is-strategy.md)
- [Partner strategy](partner-strategy.md)

## Proof depends on

- [Characterizing memory-one partner strategies](characterizing-memory-one-partner-strategies.md)

## Expansion

A nice memory-one strategy is a partner strategy exactly when $B_1 < 0$ and $B_2 < 0$, where $B_1 = \delta (T - R) p_{DD} - \delta (R - P)(1 - p_{CD}) + (1 - \delta)(T - R)$ and $B_2 = \delta (T - R) p_{DC} - \delta (R - S)(1 - p_{CD}) + (1 - \delta)(T - R)$. Both $B_i$ are minimized by $p_{CD} = p_{DC} = p_{DD} = 0$, so the unforgiving trigger strategy is the most effective enforcer of cooperation among memory-one strategies.

## Sources

- C. Hilbe, A. Traulsen, K. Sigmund, "Partners or rivals? Strategies for the iterated prisoner's dilemma", Games and Economic Behavior 92 (2015), Corollary 1 and the remark after it, <https://doi.org/10.1016/j.geb.2015.05.005> (PMC4547490).
