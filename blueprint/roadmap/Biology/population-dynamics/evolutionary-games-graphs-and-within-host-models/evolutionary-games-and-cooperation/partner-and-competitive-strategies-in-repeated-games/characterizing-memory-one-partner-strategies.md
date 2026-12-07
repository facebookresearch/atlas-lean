# Characterizing memory-one partner strategies

This page concerns nice memory-one strategies in the discounted iterated prisoner's dilemma. It asks how to decide whether such a strategy is a partner strategy, either from the entries of the strategy or from its play against two test co-players.

**Setting.** In each round of a repeated game two players choose $C$ or $D$. Payoffs to player I are $R$ (mutual cooperation), $S$ (sucker), $T$ (temptation) and $P$ (mutual defection), with $T > R > P > S$ and $2R > T + S$. Let $v(t) = (v_{CC}(t), v_{CD}(t), v_{DC}(t), v_{DD}(t))$ be the probabilities that round $t$ ends in the outcomes $(CC, CD, DC, DD)$, where the first letter is player I's action. With continuation probability (discount factor) $\delta < 1$, the expected payoffs are $\pi_I = g_I \cdot v$ and $\pi_{II} = g_{II} \cdot v$, where $g_I = (R, S, T, P)$, $g_{II} = (R, T, S, P)$ and $v = (1 - \delta) \sum_{t \ge 0} \delta^t v(t)$ is the discounted mean distribution over the outcomes $(CC, CD, DC, DD)$. A **memory-one strategy** $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$ cooperates first with probability $p_0$ and afterwards with a probability depending only on the previous outcome. Here $p_{xy}$ is the probability to cooperate after a round in which the player played $x$ and the co-player played $y$. A strategy is **nice** if it is never the first to defect ($p_0 = p_{CC} = 1$ for memory-one). A **partner strategy** is a nice strategy such that, whatever the co-player does, $\pi_I < R$ implies $\pi_{II} < R$ ([Partner strategy](partner-strategy.md)).

**Proposition.** For a nice memory-one strategy $p$ the following are equivalent:

1. $p$ is a partner strategy;
2. against AllD $= (0, 0, 0, 0; 0)$ and against $(0, 1, 1, 1; 0)$ the co-player earns less than $R$;
3. $B_1 < 0$ and $B_2 < 0$, with $B_1$ and $B_2$ defined below.

Here

$$B_1 = \delta (T - R) p_{DD} - \delta (R - P)(1 - p_{CD}) + (1 - \delta)(T - R),$$

$$B_2 = \delta (T - R) p_{DC} - \delta (R - S)(1 - p_{CD}) + (1 - \delta)(T - R).$$

For example, Tit-for-Tat $= (1, 0, 1, 0; 1)$ is a partner strategy if and only if $\delta > \frac{T - R}{T - P}$ and $\delta > \frac{T - R}{R - S}$; win-stay lose-shift $= (1, 0, 0, 1; 1)$ is one if and only if $\delta > \frac{T - R}{R - P}$ and $\delta > \frac{T - R}{T - S}$.

## Depends on

- [Is Strategy](../../../zero-determinant-strategies-in-iterated-games/is-strategy.md)
- [Partner strategy](partner-strategy.md)

## Proof depends on

- [Memory-one identity for the mean distribution](memory-one-identity-for-the-mean-distribution.md)
- [Press–Dyson determinant lemma](../../../zero-determinant-strategies-in-iterated-games/dot-product-eq-div-pd-det.md)

## Expansion

For a nice $p$, the memory-one identity $(\delta \tilde{p} - g_0) \cdot v = -(1 - \delta) p_0$, with $\tilde{p} = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$ and $g_0 = (1, 1, 0, 0)$, and $\mathbf{1} \cdot v = 1$, with $\mathbf{1} = (1, 1, 1, 1)$, express $v_{CD}$ through $v_{DC}$ and $v_{DD}$. Then $\pi_{II} \ge R$ becomes $B_2 v_{DC} + B_1 v_{DD} \ge 0$. Negative $B_1, B_2$ force $v_{DC} = v_{DD} = v_{CD} = 0$, so $\pi_I = \pi_{II} = R$. The two test strategies realize the extreme directions $v_{DD}$ and $v_{DC}$, which is why checking them suffices.

## Sources

- C. Hilbe, A. Traulsen, K. Sigmund, "Partners or rivals? Strategies for the iterated prisoner's dilemma", Games and Economic Behavior 92 (2015), Proposition 1 and the examples after its proof, <https://doi.org/10.1016/j.geb.2015.05.005> (PMC4547490).
