# Partner strategy

This page defines partner strategies in the iterated prisoner's dilemma. A player with such a strategy aims for mutual cooperation, and wants any co-player who does not go along to earn less than the mutual-cooperation payoff, whatever strategy that co-player uses.

**Setting.** In each round of a repeated game two players choose $C$ or $D$. Payoffs to player I are $R$ (mutual cooperation), $S$ (sucker), $T$ (temptation) and $P$ (mutual defection), with $T > R > P > S$ and $2R > T + S$. Let $v(t) = (v_{CC}(t), v_{CD}(t), v_{DC}(t), v_{DD}(t))$ be the probabilities that round $t$ ends in the outcomes $(CC, CD, DC, DD)$, where the first letter is player I's action. With continuation probability (discount factor) $\delta < 1$, the expected payoffs are $\pi_I = g_I \cdot v$ and $\pi_{II} = g_{II} \cdot v$, where $g_I = (R, S, T, P)$, $g_{II} = (R, T, S, P)$ and $v = (1 - \delta) \sum_{t \ge 0} \delta^t v(t)$ is the discounted mean distribution over the outcomes $(CC, CD, DC, DD)$. A strategy is **nice** if it is never the first to defect.

**Definition.** A **partner strategy** is a nice strategy such that, whatever the co-player does, $\pi_I < R \Rightarrow \pi_{II} < R$. A partner strategy is a Nash equilibrium against itself, and every best reply to it yields both players exactly $R$.

## Depends on

- [Is Strategy](../../../zero-determinant-strategies-in-iterated-games/is-strategy.md)

## Proof depends on

None.

## Sources

- C. Hilbe, A. Traulsen, K. Sigmund, "Partners or rivals? Strategies for the iterated prisoner's dilemma", Games and Economic Behavior 92 (2015), Definition 3 and the discussion after it, <https://doi.org/10.1016/j.geb.2015.05.005> (PMC4547490).
