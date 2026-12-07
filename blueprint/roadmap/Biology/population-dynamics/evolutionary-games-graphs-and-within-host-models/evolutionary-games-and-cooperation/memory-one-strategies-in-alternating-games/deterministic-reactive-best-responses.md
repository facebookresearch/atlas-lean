# Deterministic reactive best responses

This page asks which reactive strategies need to be checked to find a best response, among reactive strategies, to a fixed memory-one co-player in the strictly alternating donation game.

**Game.** Two players repeatedly choose cooperate ($C$) or defect ($D$) in a strictly alternating order: player 1 moves, then player 2 moves knowing player 1's move, and so on. Cooperating costs $c > 0$ and gives the co-player $b > c$. The game is infinitely repeated without discounting.

**Strategies.** A memory-one strategy is $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}) \in [0,1]^4$, where $p_{ij}$ is the probability of cooperating when the player's own last move was $i$ and the co-player's last move was $j$. It is reactive if $p_{CC} = p_{DC}$ and $p_{CD} = p_{DD}$ (only the co-player's move matters), and deterministic if every entry is $0$ or $1$.

**Chain and payoffs.** If player 1 uses $p$ and player 2 uses $q$, the pair of most recent moves $(a_1, a_2) \in \{CC, CD, DC, DD\}$ is a Markov chain with transition matrix $M_A(p, q)$, whose entry from $(i, j)$ to $(k, l)$ is $p_{ij}(k)\,q_{jk}(l)$, where $p_{ij}(C) = p_{ij}$, $p_{ij}(D) = 1 - p_{ij}$, and likewise for $q$: player 1 reacts to the previous pair, and player 2 then reacts to its own previous move and to player 1's new move. For a stationary distribution, a probability vector $v = (v_{CC}, v_{CD}, v_{DC}, v_{DD})$ with $v = v M_A(p, q)$, the payoff of $p$ against $q$ is $\pi(p, q) = (v_{CC} + v_{DC})\,b - (v_{CC} + v_{CD})\,c$; when the stationary distribution is not unique, the first moves must be specified. The game of $p$ against $q$ is the chain $M_A(p, q)$. Among reactive strategies, a best response to $q$ is a reactive $\hat p$ with $\pi(\hat p, q) \ge \pi(p', q)$ for every reactive $p'$.

**Proposition.** Let $q$ be a memory-one strategy. If the payoffs against $q$ of the four deterministic reactive strategies ALLD $=(0,0,0,0)$, ALLC $=(1,1,1,1)$, TFT $=(1,0,1,0)$ and ATFT $=(0,1,0,1)$ are well defined, that is, each of these four games has a unique stationary distribution, then among reactive strategies a best response to $q$ can be chosen deterministic.

## Depends on

- [Markov chain and payoffs of the alternating game](markov-chain-and-payoffs-of-the-alternating-game.md)

## Proof depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Proof sketch

A reactive strategy's payoff against $q$ is monotone in each of its two entries (Lemma 1 of the source's Supplementary Note 2). So, within the two-dimensional set of reactive strategies, a best response can be taken at one of the four vertices, which are the deterministic reactive strategies.

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Supplementary Information, Supplementary Note 2 (Proposition 3), <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
