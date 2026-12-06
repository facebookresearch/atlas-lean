# Alternating donation game between memory-one players

**Game.** Two players repeatedly choose cooperate ($C$) or defect ($D$) in a strictly alternating order: player 1 moves, then player 2 moves knowing player 1's move, and so on. Payoffs attach to individual actions as in the donation game: cooperating costs $c > 0$ and gives the co-player $b > c$ (equivalently $R = b - c$, $S = -c$, $T = b$, $P = 0$). The game is infinitely repeated without discounting.

**Strategies.** A memory-one strategy is $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}) \in [0,1]^4$, where $p_{ij}$ is the probability of cooperating when the player's own last move was $i$ and the co-player's last move was $j$. It is reactive if $p_{CC} = p_{DC}$ and $p_{CD} = p_{DD}$ (only the co-player's move matters), and deterministic if every entry is $0$ or $1$. With implementation errors at rate $\varepsilon$, where $0 < \varepsilon < 1/2$, the effective strategy is $p_\varepsilon = (1-\varepsilon)p + \varepsilon(1-p)$.

**Payoffs.** If player 1 uses $p$ and player 2 uses $q$, the pair of most recent moves $(a_1, a_2) \in \{CC, CD, DC, DD\}$ is a Markov chain with transition matrix

$$M_A = \begin{pmatrix}
p_{CC}q_{CC} & p_{CC}(1-q_{CC}) & (1-p_{CC})q_{CD} & (1-p_{CC})(1-q_{CD}) \\
p_{CD}q_{DC} & p_{CD}(1-q_{DC}) & (1-p_{CD})q_{DD} & (1-p_{CD})(1-q_{DD}) \\
p_{DC}q_{CC} & p_{DC}(1-q_{CC}) & (1-p_{DC})q_{CD} & (1-p_{DC})(1-q_{CD}) \\
p_{DD}q_{DC} & p_{DD}(1-q_{DC}) & (1-p_{DD})q_{DD} & (1-p_{DD})(1-q_{DD})
\end{pmatrix}:$$

player 1 reacts to the previous pair, and player 2 then reacts to its own previous move and to player 1's new move. For a stationary distribution $v = v M_A$ with $v = (v_{CC}, v_{CD}, v_{DC}, v_{DD})$, the long-run payoffs are

$$\pi_1 = (v_{CC} + v_{DC})\,b - (v_{CC} + v_{CD})\,c, \qquad \pi_2 = (v_{CC} + v_{CD})\,b - (v_{CC} + v_{DC})\,c .$$

The stationary distribution is unique when both strategies are fully stochastic, as the effective strategies $p_\varepsilon$ and $q_\varepsilon$ are; when it is not unique, the first moves must be specified.

**Reduction of best responses.** Let $q$ be a memory-one strategy.

1. For every memory-one $p$ and every stationary distribution $v$ of $M_A(p, q)$ there is a reactive $\tilde p$ for which $v$ is a stationary distribution of $M_A(\tilde p, q)$, so that $v$ gives the same payoffs against $q$; $M_A(\tilde p, q)$ may have other stationary distributions, and the first moves must then be specified to select $v$.
2. If the payoffs against $q$ of the four deterministic reactive strategies ALLD $=(0,0,0,0)$, ALLC $=(1,1,1,1)$, TFT $=(1,0,1,0)$ and ATFT $=(0,1,0,1)$ are well defined, that is, each of these four games has a unique stationary distribution, then among reactive strategies a best response to $q$ can be chosen deterministic.

Hence, under the condition of item 2, and if the payoff of $q$ against itself is well defined, as the source's Theorem 1 assumes, $q$ is a Nash equilibrium ($\pi(q,q) \ge \pi(p,q)$ for all memory-one $p$) if and only if $\pi(q,q)$ is at least the payoff against $q$ of each of ALLD, ALLC, TFT and ATFT. In the alternating game a player can thus afford to remember strictly less than the opponent: the co-player's last move suffices for a best response.

## Proof depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)
- [Uniqueness of the stationary distribution of a primitive chain](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-unique.md)

## Remarks

Park, Nowak and Hilbe state the uniqueness "when the players' strategies $p$ and $q$ are fully stochastic, or when the error rate is positive" (Methods, "Calculation of payoffs"). The bound $\varepsilon < 1/2$ is that of their Supplementary Note 2 ("Alternating games with implementation errors": "with $0 < \varepsilon < 1/2$"), where $p_\varepsilon$ lies in $[\varepsilon, 1-\varepsilon]^4$ and every entry of $M_A(p_\varepsilon, q_\varepsilon)$ is positive; the main text leaves it implicit, in calling $\varepsilon$ the probability of a mistake and in placing a player's effective cooperation probability between $\varepsilon$ and $1 - \varepsilon$ (Model description).

Item 1 is Proposition 1 of Supplementary Note 2, whose $\tilde p = (\tilde p_C, \tilde p_D)$ solves $(v_{CC} + v_{DC})\,\tilde p_C = v_{CC}\,p_{CC} + v_{DC}\,p_{DC}$ and $(v_{CD} + v_{DD})\,\tilde p_D = v_{CD}\,p_{CD} + v_{DD}\,p_{DD}$. By the source's remark (c) after it, $\tilde p$ need not be unique, and $M_A(\tilde p, q)$ may have a second stationary distribution: for $p = (0,0,1,0)$ against GRIM $= (1,0,0,0)$, everyone defecting, $v = (0,0,0,1)$, is the only stationary distribution, every reactive $(\tilde p_C, 0)$ has it, and $\tilde p = (1,0)$ also has $(1,0,0,0)$, so that player 1 must then defect in the first round.

Item 2 is Proposition 3 of Supplementary Note 2, and the criterion is its Theorem 1, which assumes the payoffs, its Eqs. (15) and (16), well defined. The source states that "those cases in which some of the expressions in Eqs. (15) and (16) cannot be evaluated (for example, when $q_{CC} = 1$ and $q_{DD} = 0$), correspond to those cases in which the invariant distribution $v$ according to Eq. (6) is not unique" (remark after Theorem 1); this fails for the payoff (15) of $q$ against itself; see the Expansion. It adds: "In that case, one can resolve the ambiguity by defining an initial cooperation probability for the very first round. In this way, all relevant payoffs become well-defined, and condition (17) remains valid."

## Proof sketch

In the alternating game player 2's move in a round depends on player 1's move in that same round, while player 1's move depends on the pair from the previous round. With $q$ fixed, player 1's own last move influences the future only through player 1's own choice, so player 1 can replace $p$ by a reactive strategy that cooperates, after each co-player move $j$, with the $v$-weighted average of $p_{Cj}$ and $p_{Dj}$ (any value when $v_{Cj} + v_{Dj} = 0$, by the source's Eq. (9)); $v$ is then also a stationary distribution of the new chain, which the first moves select when it is not the only one (Proposition 1 and remark (c) of Supplementary Note 2). Supplementary Note 2 then shows, since a reactive strategy's payoff is monotone in each of its two entries (its Lemma 1), that within the two-dimensional set of reactive strategies a best response can be taken at one of the four vertices, the deterministic reactive strategies. This parallels the Press–Dyson observation for the simultaneous game that remembering more than the opponent gives no advantage. The simultaneous game uses a different matrix $M_S$, in which both players react to the same previous pair.

## Expansion

The following is derived here, not stated in the source. For $q = (0,0,1,1)$, $M_A(q,q)$ sends $CC \to DD \to CC$ and $CD \to DC \to CD$, so it has the two stationary distributions $(1/2,0,0,1/2)$ and $(0,1/2,1/2,0)$; yet the expression (15) for the payoff of $q$ against itself evaluates, to $(b-c)/2$, the payoff of both, and against this $q$ each of the four games of ALLD, ALLC, TFT and ATFT has a unique stationary distribution.

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Model description, "A recipe for identifying Nash equilibria for alternating games", Methods ("Calculation of payoffs", Eqs. 8–9), and Supplementary Information, Supplementary Notes 1 and 2 (Proposition 1 and remark (c) after it, Eq. (9), Lemma 1, Proposition 3, Eqs. (15)–(16), Theorem 1 and the remark after it, "Alternating games with implementation errors"), <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
