# Nash equilibria of the one-shot transparent anti-coordination game

**Setting.** A one-shot transparent game (each player sees the partner's choice with probability $p_{12}$ for player 1 and $p_{21}$ for player 2, with $p_{12}, p_{21} \ge 0$ and $p_{12} + p_{21} \le 1$; strategies $(s_1; s_2; s_3)$ give the probability of $A_1$ when not seeing, seeing $A_1$, seeing $A_2$) with payoffs $R$ ($A_1$ vs $A_1$), $S$ ($A_1$ vs $A_2$), $T$ ($A_2$ vs $A_1$), $P$ ($A_2$ vs $A_2$). In the anti-coordination game $A_1$ = insist, $A_2$ = accommodate, and $S > T > R > P$.

**Dominance.** Let $E_{a,b}$ be the expected payoff of equation (1), a polynomial in $a$ and $b$ that is the payoff of a player who sees the partner's choice with probability $a$ while the partner sees the player's with probability $b$ when $a, b \ge 0$ and $a + b \le 1$. For every $a \ge 0$ and every real $b$, any $(s_1; s_2; s_3)$ is dominated for $E_{a,b}$ by $(s_1; 0; s_3)$ and by $(s_1; s_2; 1)$: a player who sees the partner act should do the opposite.

**Theorem.** Assume $p_{12} \le p_{21}$. Among pairs of strategies of the form $(s_1; 0; 1)$, the game has the following pure Nash equilibria:
- player 1 plays $(0;0;1)$, player 2 plays $(1;0;1)$, iff $\dfrac{p_{21}}{1 - p_{12}} \le \dfrac{T - R}{S - R}$ (condition (5));
- player 1 plays $(1;0;1)$, player 2 plays $(0;0;1)$, iff $\dfrac{p_{12}}{1 - p_{21}} \le \dfrac{T - R}{S - R}$ (condition (6), taken to hold when $p_{21} = 1$, where $p_{12} = 0$);
- both play $(1;0;1)$ when (6) is not satisfied.

Condition (5) implies (6). When (5) holds, the pair in which player $i$ plays $(s^i_1; 0; 1)$ with

$$s^1_1 = \frac{(1 - p_{21})(S - P) - p_{12}(T - P)}{(1 - p_{12} - p_{21})(T + S - P - R)}, \qquad s^2_1 = \frac{(1 - p_{12})(S - P) - p_{21}(T - P)}{(1 - p_{12} - p_{21})(T + S - P - R)}$$

is also a Nash equilibrium.

The same classification holds for every one-shot transparent game with $S > T > R$ and $S > P$, which includes Hawk–Dove (Snowdrift) and Leader games.

**Example.** With $(S, T, R, P) = (4, 3, 2, 1)$ and $p_{12} = p_{21} = p$, among pairs of strategies of the form $(s_1; 0; 1)$: for $0 \le p < 1/3$ the Nash equilibria are the two asymmetric pure ones and a symmetric one with blind insisting probability $(3 - 5p)/(4 - 8p)$; for $1/3 < p \le 1/2$ the only one is that both insist unless they see the partner insist.

## Remarks

The source presents these lists as all the Nash equilibria of the game: when (5) holds "there are two pure-strategy and one mixed-strategy NE", and "Otherwise there is only one pure-strategy NE" (Propositions 4 and 8); for the Example, "For $p_{\mathrm{see}} \ge 1/3$, $(1; 0; 1)$ is the only NE" (Corollary 7). Its proof takes the best responses among the strategies $(s_1; 0; 1)$, by Lemma 5 (proof of Lemma 6). These claims fail: the lists are not complete over all strategies, and among the strategies $(s_1; 0; 1)$ the case of equality in (6) and the Example at $p = 1/3$ have further equilibria; see the Expansion.

The source calls the equilibrium given by $s^1_1$ and $s^2_1$ mixed; this fails when (5) holds with equality and $p_{12} = p_{21}$, see the Expansion.

The source's Lemma 5 adds that "The dominance of $(s_1; 0; s_3)$ is strict when $s_1 > 0$, the dominance of $(s_1; s_2; 1)$ is strict when $s_1 < 1$" (Methods), strict dominance being Definition 2's, with both inequalities strict; this fails, see the Expansion.

The source assumes $0 < p_{12}, p_{21} < 1$ "for the sake of simplicity", since otherwise the game is equivalent to the classic sequential or simultaneous game (Methods, "Analysis of one-shot transparent games"), and that $p_{12} + p_{21} \le 1$ (Methods, "Transparent games between two players").

## Expansion

Against $(1;0;1)$, player 2's payoff from $(s_1; 0; 1)$ is $T + s_1\big(p_{12}(S - R) + p_{21}(T - R) - (T - R)\big)$ since with probability $p_{12}$ player 1 sees player 2 insist and yields, and with probability $p_{21}$ player 2 sees player 1 insist and yields; so accommodating blindly is a best response exactly when the coefficient $p_{12}(S - R) - (1 - p_{21})(T - R)$ is $\le 0$, which is condition (6), and insisting blindly exactly when it is $\ge 0$ (Eq. (8) in the proof of Lemma 6, before any division); this best-response lemma yields the pure equilibria among the strategies $(s_1; 0; 1)$. The mixed equilibrium equalizes the partner's payoffs from insisting and accommodating when unseen. Unlike the simultaneous game, visibility rewards acting first, so in the iterated game fast players can secure the insisting role, which suppresses turn-taking cooperation at high transparency.

Derived, not stated in the source: the source's claims quoted under Remarks fail in these cases. With $(S, T, R, P) = (4, 3, 2, 1)$ and $p_{12} = p_{21} = 1/4$, the pair $((1; 0; 0), (1; 0; 0))$ is a Nash equilibrium, while $((1; 0; 1), (1; 0; 1))$ is not; and with $p_{12} = p_{21} = 2/5$, the pair $((0; 0; 1), (1; 1; 1))$ is a Nash equilibrium. Among the strategies $(s_1; 0; 1)$, when (6) holds with equality both playing $(1; 0; 1)$ is also a Nash equilibrium, for instance with $p_{12} = 1/5$ and $p_{21} = 3/5$, where (5) fails. When (5) holds with equality, $s^2_1 = 1$; if moreover $p_{12} = p_{21}$, then also $s^1_1 = 1$, so the equilibrium given by (7) is the pure pair $((1; 0; 1), (1; 0; 1))$, as at $p_{12} = p_{21} = 1/3$ in the Example. At $p = 1/3$ in the Example, conditions (5) and (6) hold with equality, so the asymmetric pairs are equilibria too; the Example therefore states $p > 1/3$. When $s_2 = 0$ the strategies $(s_1; 0; s_3)$ and $(s_1; s_2; s_3)$ coincide, so neither inequality of Definition 2 is strict, whatever $s_1$; likewise $(s_1; s_2; 1)$ and $(s_1; s_2; s_3)$ coincide when $s_3 = 1$.

## Sources

- A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule, F. Wolf, "Emergence and suppression of cooperation by action visibility in transparent games", PLoS Computational Biology 16(1) (2020) e1007588, Methods: the subsections "Transparent games between two players" and "Analysis of one-shot transparent games" (the assumptions $0 < p_{12}, p_{21} < 1$ and $p_{12} + p_{21} \le 1$), equation (1), Definition 1, Lemma 5, Lemma 6 with its proof, Proposition 4 with conditions (5)–(8), Remark 1, Corollary 7 and Proposition 8, <https://doi.org/10.1371/journal.pcbi.1007588>, PMCID: PMC6975562.
