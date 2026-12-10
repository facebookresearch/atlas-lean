# Memory-one identity for the mean distribution

This page concerns a repeated two-player game in which player I uses a memory-one strategy and the co-player uses any strategy. It asks which linear relation the discounted or undiscounted mean distribution over round outcomes must satisfy, whatever the co-player does.

**Setting.** In each round of a repeated game two players choose $C$ or $D$. Let $v(t) = (v_{CC}(t), v_{CD}(t), v_{DC}(t), v_{DD}(t))$ be the probabilities that round $t$ ends in the outcomes $(CC, CD, DC, DD)$, where the first letter is player I's action and the second is player II's action. With continuation probability (discount factor) $\delta < 1$, $v = (1 - \delta) \sum_{t \ge 0} \delta^t v(t)$ is the discounted mean distribution over the outcomes $(CC, CD, DC, DD)$. Without discounting, the limiting mean distribution is $v = \lim_{\tau \to \infty} \frac{1}{\tau + 1} \sum_{t=0}^{\tau} v(t)$, when this limit exists. A **memory-one strategy** $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$ cooperates first with probability $p_0$ and afterwards with a probability depending only on the previous outcome. Here $p_{xy}$ is the probability to cooperate after a round in which the player played $x$ and the co-player played $y$.

**Lemma.** If player I uses $p$ and player II uses any strategy, then with $\tilde{p} = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$ and $g_0 = (1, 1, 0, 0)$,

$$(\delta \tilde{p} - g_0) \cdot v = -(1 - \delta) p_0 ;$$

without discounting, $(\tilde{p} - g_0) \cdot v = 0$ whenever the limiting mean distribution exists.

## Depends on

- [Is Strategy](../../../zero-determinant-strategies-in-iterated-games/is-strategy.md)

## Proof depends on

None.

## Expansion

The lemma telescopes the probability $q_I(t)$ that player I cooperates in round $t$: $\delta q_I(t+1) - q_I(t) = (\delta \tilde{p} - g_0) \cdot v(t)$, and the discounted sum of the left side is $-(1 - \delta) p_0$. The same identity underlies the Press-Dyson zero-determinant strategies.

## Sources

- C. Hilbe, A. Traulsen, K. Sigmund, "Partners or rivals? Strategies for the iterated prisoner's dilemma", Games and Economic Behavior 92 (2015), Lemma 1, <https://doi.org/10.1016/j.geb.2015.05.005> (PMC4547490).
