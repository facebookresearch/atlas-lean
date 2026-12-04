# Partner strategies in the noisy alternating game

Consider the strictly alternating donation game (benefit $b$, cost $c$, $b > c > 0$) in which each intended action is flipped with probability $\varepsilon$, where $0 < \varepsilon < 1/2$. A memory-one strategy is self-cooperative if it yields the mutual cooperation payoff $b - c$ against itself as errors become rare, $\varepsilon \to 0$, and a memory-one partner strategy is a self-cooperative Nash equilibrium. Partners exist only if

$$\varepsilon < \frac{1}{2}\left(1 - \frac{c}{b}\right),$$

and for every such $\varepsilon$ they are exactly the strategies $q$ with

$$q_{CC} = q_{DC} = 1, \qquad q_{CD} \le 1 - \frac{c}{(1-2\varepsilon)\,b}, \qquad q_{DD} = \frac{(1-2\varepsilon)\,(b + \varepsilon c\, q_{CD}) - c}{(1-2\varepsilon)\,(b + \varepsilon c)} .$$

These conditions describe a line segment in strategy space with endpoints

- Generous Tit-for-Tat, $\mathrm{GTFT} = \left(1,\ 1 - \frac{c}{(1-2\varepsilon)b},\ 1,\ 1 - \frac{c}{(1-2\varepsilon)b}\right)$, and
- Stochastic Firm-but-Fair, $\mathrm{SFBF} = \left(1,\ 0,\ 1,\ \frac{(1-2\varepsilon)b - c}{(1-2\varepsilon)(b + \varepsilon c)}\right)$.

Consequences:

- a partner always reciprocates a co-player's cooperation ($q_{CC} = q_{DC} = 1$) and cooperates with a precisely tuned probability after the co-player defects;
- no deterministic memory-one strategy is a partner, whereas in the simultaneous game Win-Stay Lose-Shift is a partner for $b > 2c$, provided the error rate is sufficiently small;
- SFBF, the endpoint with $q_{CD} = 0$, is the only strategy that is deterministic except that it randomizes after mutual defection and is a Nash equilibrium, and it is the unique memory-one strategy that can sustain cooperation while retaliating against unconditional defectors in the strongest possible way;
- every partner can be neutrally invaded by strategies with $q_{CC} = q_{DC} = 1$, such as ALLC and TFT, so cooperation may be less robust than in the simultaneous game.

## Depends on

- [Alternating donation game between memory-one players](alternating-game-markov-chain-and-reactive-best-responses.md)
- [Nash equilibria of memory-one strategies in the alternating game](nash-equilibria-of-memory-one-strategies-in-alternating-games.md)

## Remarks

The bound $0 < \varepsilon < 1/2$ is that of the Supplementary Information (Supplementary Note 2, "Alternating games with implementation errors": errors occur "with $0 < \epsilon < \frac{1}{2}$"), where the effective strategies lie in $[\varepsilon, 1-\varepsilon]^4$; the main text leaves it implicit, in calling $\varepsilon$ the probability of a mistake and in placing a player's effective cooperation probability "between $\varepsilon$ and $1 - \varepsilon$" (Results, "Model description").

The definition of partners is the source's (Supplementary Note 2, before Theorem 3): "We call a memory-1 strategy q self-cooperative if it yields the mutual cooperation payoff against itself as errors become rare, $\epsilon \to 0$ (in particular, it must satisfy $q_{CC} = 1$). … Partners are again those Nash equilibria that are self-cooperative".

## Proof sketch

With $\varepsilon > 0$ every effective strategy is fully stochastic, so the stationary distribution is unique, and strategies with $q_{CC} = 1$ no longer earn $b - c$ against each other; they differ in how fast they restore cooperation after an error and in how much they gain from the co-player's mistakes. The deviations to ALLC and TFT, automatically neutral without errors, now give binding constraints, and the last condition is exactly the requirement that neither has a selective advantage against $q$; the deviation to ALLD gives the bound on $q_{CD}$. Setting $q_{CD}$ to its upper bound gives GTFT (substituting into the $q_{DD}$ formula returns the same value), and $q_{CD} = 0$ gives SFBF. The SFBF entry $q_{DD}$ is positive exactly when $(1-2\varepsilon)b > c$, which is the error threshold.

## Expansion

Without the bound on $\varepsilon$, or with partners defined as the Nash equilibria that are fully cooperative in the absence of errors, the statement fails (derived here, not stated in the source). For $\varepsilon \ge 1/2$, ALLC is a self-cooperative Nash equilibrium: against ALLC a player earns $(1-\varepsilon)b$ minus $c$ times its own effective cooperation rate, which is at least $1 - \varepsilon$, ALLC's own, when $\varepsilon \ge 1/2$; and at $\varepsilon = 1/2$ the formulas above divide by $1 - 2\varepsilon = 0$. With $b = 3c$, TFT $= (1, 0, 1, 0)$ is a Nash equilibrium at the threshold $\varepsilon = \frac12\big(1 - \frac cb\big) = \frac13$, and the equalizer $\big(1, \frac78, \frac18, 0\big)$ is one at $\varepsilon = \frac1{10}$; both cooperate forever in the absence of errors, but neither is self-cooperative, since each earns $(b - c)/2$ against itself as $\varepsilon \to 0$, and the equalizer has $q_{DC} = \frac18$.

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Results ("Model description"; "Equilibria in alternating games with errors", Eqs. (5)–(7)), Discussion and Fig. 2, and Supplementary Information, Supplementary Note 2 ("Alternating games with implementation errors", Theorem 3 with the definitions before it and remark (b) after it) and Supplementary Fig. 1, <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
