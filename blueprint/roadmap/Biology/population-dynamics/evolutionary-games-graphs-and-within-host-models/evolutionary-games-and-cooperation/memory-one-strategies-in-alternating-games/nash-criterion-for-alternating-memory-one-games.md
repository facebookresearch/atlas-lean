# Nash criterion for alternating memory-one games

This page gives a finite test for whether a memory-one strategy is a Nash equilibrium of the strictly alternating donation game. The test compares the strategy's payoff against itself with the payoffs of a few fixed deviations.

**Game.** Two players repeatedly choose cooperate ($C$) or defect ($D$) in a strictly alternating order: player 1 moves, then player 2 moves knowing player 1's move, and so on. Cooperating costs $c > 0$ and gives the co-player $b > c$. The game is infinitely repeated without discounting.

**Strategies.** A memory-one strategy is $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}) \in [0,1]^4$, where $p_{ij}$ is the probability of cooperating when the player's own last move was $i$ and the co-player's last move was $j$. It is reactive if $p_{CC} = p_{DC}$ and $p_{CD} = p_{DD}$, and deterministic if every entry is $0$ or $1$. The four deterministic reactive strategies are ALLD $=(0,0,0,0)$, ALLC $=(1,1,1,1)$, TFT $=(1,0,1,0)$ and ATFT $=(0,1,0,1)$.

**Chain and payoffs.** If player 1 uses $p$ and player 2 uses $q$, the pair of most recent moves $(a_1, a_2) \in \{CC, CD, DC, DD\}$ is a Markov chain with transition matrix $M_A(p, q)$, whose entry from $(i, j)$ to $(k, l)$ is $p_{ij}(k)\,q_{jk}(l)$, where $p_{ij}(C) = p_{ij}$, $p_{ij}(D) = 1 - p_{ij}$, and likewise for $q$: player 1 reacts to the previous pair, and player 2 then reacts to its own previous move and to player 1's new move. For a stationary distribution, a probability vector $v = (v_{CC}, v_{CD}, v_{DC}, v_{DD})$ with $v = v M_A(p, q)$, the payoff of $p$ against $q$ is $\pi(p, q) = (v_{CC} + v_{DC})\,b - (v_{CC} + v_{CD})\,c$. When the stationary distribution is not unique, the first moves must be specified to select $v$. The game of $p$ against $q$ is the chain $M_A(p, q)$.

**Theorem.** Let $q$ be a memory-one strategy. Assume that the payoffs against $q$ of ALLD, ALLC, TFT and ATFT are well defined, that is, each of these four games has a unique stationary distribution. Assume also that the payoff of $q$ against itself is well defined, that is, $\pi(q,q)$ takes the same value at every stationary distribution of $M_A(q, q)$. Then $q$ is a Nash equilibrium ($\pi(q,q) \ge \pi(p,q)$ for all memory-one $p$) if and only if $\pi(q,q)$ is at least the payoff against $q$ of each of ALLD, ALLC, TFT and ATFT.

## Depends on

- [Markov chain and payoffs of the alternating game](markov-chain-and-payoffs-of-the-alternating-game.md)

## Proof depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)
- [Reactive reduction in the alternating game](reactive-reduction-in-the-alternating-game.md)
- [Deterministic reactive best responses](deterministic-reactive-best-responses.md)

## Remarks

The source's Theorem 1 assumes its payoff expressions, its Eqs. (15) and (16), well defined. The source states that "those cases in which some of the expressions in Eqs. (15) and (16) cannot be evaluated (for example, when $q_{CC} = 1$ and $q_{DD} = 0$), correspond to those cases in which the invariant distribution $v$ according to Eq. (6) is not unique" (remark after Theorem 1). This fails for the payoff of $q$ against itself; see the Expansion. It adds: "In that case, one can resolve the ambiguity by defining an initial cooperation probability for the very first round. In this way, all relevant payoffs become well-defined, and condition (17) remains valid." In the alternating game a player can thus afford to remember strictly less than the opponent: the co-player's last move suffices for a best response.

## Proof sketch

By the reactive reduction, every payoff of a memory-one $p$ against $q$ is also the payoff of a reactive strategy against $q$. By the deterministic reduction, a best response to $q$ among reactive strategies can be taken among ALLD, ALLC, TFT and ATFT. So no memory-one $p$ does better against $q$ than $q$ itself exactly when none of these four does.

## Expansion

The following is derived here, not stated in the source. For $q = (0,0,1,1)$, $M_A(q,q)$ sends $CC \to DD \to CC$ and $CD \to DC \to CD$, so it has the two stationary distributions $(1/2,0,0,1/2)$ and $(0,1/2,1/2,0)$. Yet the source's expression for the payoff of $q$ against itself (its Eq. (15)) evaluates to $(b-c)/2$, the payoff of both. Against this $q$, each of the four games of ALLD, ALLC, TFT and ATFT has a unique stationary distribution.

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Supplementary Information, Supplementary Note 2 (Theorem 1 and the remark after it), <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
