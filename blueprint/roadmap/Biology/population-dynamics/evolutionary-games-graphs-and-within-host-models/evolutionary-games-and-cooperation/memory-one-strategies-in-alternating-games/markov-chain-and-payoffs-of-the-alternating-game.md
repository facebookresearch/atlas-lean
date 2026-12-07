# Markov chain and payoffs of the alternating game

This page sets up the strictly alternating donation game between two memory-one players: the Markov chain on the players' most recent moves, and the long-run payoffs read from a stationary distribution of that chain.

**Game.** Two players repeatedly choose cooperate ($C$) or defect ($D$) in a strictly alternating order: player 1 moves, then player 2 moves knowing player 1's move, and so on. Payoffs attach to individual actions as in the donation game: cooperating costs $c > 0$ and gives the co-player $b > c$ (equivalently $R = b - c$, $S = -c$, $T = b$, $P = 0$). The game is infinitely repeated without discounting.

**Strategies.** A memory-one strategy is $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}) \in [0,1]^4$, where $p_{ij}$ is the probability of cooperating when the player's own last move was $i$ and the co-player's last move was $j$. It is fully stochastic if every entry lies strictly between $0$ and $1$. With implementation errors at rate $\varepsilon$, where $0 < \varepsilon < 1/2$, the effective strategy is $p_\varepsilon = (1-\varepsilon)p + \varepsilon(1-p)$.

**Definition.** If player 1 uses $p$ and player 2 uses $q$, the pair of most recent moves $(a_1, a_2) \in \{CC, CD, DC, DD\}$ is a Markov chain with transition matrix
$$M_A = \begin{pmatrix}
p_{CC}q_{CC} & p_{CC}(1-q_{CC}) & (1-p_{CC})q_{CD} & (1-p_{CC})(1-q_{CD}) \\
p_{CD}q_{DC} & p_{CD}(1-q_{DC}) & (1-p_{CD})q_{DD} & (1-p_{CD})(1-q_{DD}) \\
p_{DC}q_{CC} & p_{DC}(1-q_{CC}) & (1-p_{DC})q_{CD} & (1-p_{DC})(1-q_{CD}) \\
p_{DD}q_{DC} & p_{DD}(1-q_{DC}) & (1-p_{DD})q_{DD} & (1-p_{DD})(1-q_{DD})
\end{pmatrix}:$$
player 1 reacts to the previous pair, and player 2 then reacts to its own previous move and to player 1's new move. For a stationary distribution $v = v M_A$, a probability vector $v = (v_{CC}, v_{CD}, v_{DC}, v_{DD})$, the long-run payoffs are
$$\pi_1 = (v_{CC} + v_{DC})\,b - (v_{CC} + v_{CD})\,c, \qquad \pi_2 = (v_{CC} + v_{CD})\,b - (v_{CC} + v_{DC})\,c .$$
The stationary distribution is unique when both strategies are fully stochastic, as the effective strategies $p_\varepsilon$ and $q_\varepsilon$ are; when it is not unique, the first moves must be specified.

## Depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Proof depends on

- [Uniqueness of the stationary distribution of a primitive chain](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-unique.md)

## Remarks

Park, Nowak and Hilbe state the uniqueness "when the players' strategies $p$ and $q$ are fully stochastic, or when the error rate is positive" (Methods, "Calculation of payoffs"). The bound $\varepsilon < 1/2$ is that of their Supplementary Note 2 ("Alternating games with implementation errors": "with $0 < \varepsilon < 1/2$"), where $p_\varepsilon$ lies in $[\varepsilon, 1-\varepsilon]^4$ and every entry of $M_A(p_\varepsilon, q_\varepsilon)$ is positive. The main text leaves it implicit, in calling $\varepsilon$ the probability of a mistake and in placing a player's effective cooperation probability between $\varepsilon$ and $1 - \varepsilon$ (Model description).

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Methods ("Calculation of payoffs", Eqs. (8)–(9)), <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
