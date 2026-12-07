# Reactive reduction in the alternating game

This page asks whether, against a fixed memory-one co-player in the strictly alternating donation game, a player who remembers both last moves can be replaced by one who remembers only the co-player's last move, without changing the long-run outcome.

**Game.** Two players repeatedly choose cooperate ($C$) or defect ($D$) in a strictly alternating order: player 1 moves, then player 2 moves knowing player 1's move, and so on. Cooperating costs $c > 0$ and gives the co-player $b > c$. The game is infinitely repeated without discounting.

**Strategies.** A memory-one strategy is $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}) \in [0,1]^4$, where $p_{ij}$ is the probability of cooperating when the player's own last move was $i$ and the co-player's last move was $j$. It is reactive if $p_{CC} = p_{DC}$ and $p_{CD} = p_{DD}$ (only the co-player's move matters); a reactive strategy is also written $(p_C, p_D)$, with $p_C = p_{CC} = p_{DC}$ and $p_D = p_{CD} = p_{DD}$.

**Chain and payoffs.** If player 1 uses $p$ and player 2 uses $q$, the pair of most recent moves $(a_1, a_2) \in \{CC, CD, DC, DD\}$ is a Markov chain with transition matrix $M_A(p, q)$, whose entry from $(i, j)$ to $(k, l)$ is $p_{ij}(k)\,q_{jk}(l)$, where $p_{ij}(C) = p_{ij}$, $p_{ij}(D) = 1 - p_{ij}$, and likewise for $q$: player 1 reacts to the previous pair, and player 2 then reacts to its own previous move and to player 1's new move. A stationary distribution is a probability vector $v = (v_{CC}, v_{CD}, v_{DC}, v_{DD})$ with $v = v M_A$, and the long-run payoffs are $\pi_1 = (v_{CC} + v_{DC})\,b - (v_{CC} + v_{CD})\,c$ and $\pi_2 = (v_{CC} + v_{CD})\,b - (v_{CC} + v_{DC})\,c$. When the stationary distribution is not unique, the first moves must be specified.

**Proposition.** Let $q$ be a memory-one strategy. For every memory-one $p$ and every stationary distribution $v$ of $M_A(p, q)$ there is a reactive $\tilde p$ for which $v$ is a stationary distribution of $M_A(\tilde p, q)$, so that $v$ gives the same payoffs against $q$; $M_A(\tilde p, q)$ may have other stationary distributions, and the first moves must then be specified to select $v$.

## Depends on

- [Markov chain and payoffs of the alternating game](markov-chain-and-payoffs-of-the-alternating-game.md)

## Proof depends on

None.

## Remarks

In the source, $\tilde p = (\tilde p_C, \tilde p_D)$ solves $(v_{CC} + v_{DC})\,\tilde p_C = v_{CC}\,p_{CC} + v_{DC}\,p_{DC}$ and $(v_{CD} + v_{DD})\,\tilde p_D = v_{CD}\,p_{CD} + v_{DD}\,p_{DD}$. By the source's remark (c) after it, $\tilde p$ need not be unique, and $M_A(\tilde p, q)$ may have a second stationary distribution. For example, take $p = (0,0,1,0)$ against GRIM $= (1,0,0,0)$. Then everyone defecting, $v = (0,0,0,1)$, is the only stationary distribution, and every reactive $(\tilde p_C, 0)$ has it. But $\tilde p = (1,0)$ also has $(1,0,0,0)$, so player 1 must then defect in the first round.

## Proof sketch

In the alternating game player 2's move in a round depends on player 1's move in that same round, while player 1's move depends on the pair from the previous round. With $q$ fixed, player 1's own last move influences the future only through player 1's own choice. So player 1 can replace $p$ by a reactive strategy that cooperates, after each co-player move $j$, with the $v$-weighted average of $p_{Cj}$ and $p_{Dj}$ (any value when $v_{Cj} + v_{Dj} = 0$). Then $v$ is also a stationary distribution of the new chain, which the first moves select when it is not the only one. This parallels the Press–Dyson observation for the simultaneous game that remembering more than the opponent gives no advantage. The simultaneous game uses a different matrix $M_S$, in which both players react to the same previous pair.

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Supplementary Information, Supplementary Note 2 (Proposition 1 and remark (c) after it), <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
