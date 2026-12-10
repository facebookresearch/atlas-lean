# Partner strategies in the noisy alternating game

Consider the strictly alternating donation game (benefit $b$, cost $c$, $b > c > 0$) in which each intended action is flipped with probability $\varepsilon$, where $0 < \varepsilon < 1/2$. A memory-one strategy is self-cooperative if it yields the mutual cooperation payoff $b - c$ against itself as errors become rare, $\varepsilon \to 0$, and a memory-one partner strategy is a self-cooperative Nash equilibrium. Partners exist only if

$$\varepsilon < \frac{1}{2}\left(1 - \frac{c}{b}\right),$$

and for every such $\varepsilon$ the Nash equilibria with $q_{CC} = q_{DC} = 1$ are exactly the strategies $q$ with

$$q_{CC} = q_{DC} = 1, \qquad q_{CD} \le 1 - \frac{c}{(1-2\varepsilon)\,b}, \qquad q_{DD} = \frac{(1-2\varepsilon)\,(b + \varepsilon c\, q_{CD}) - c}{(1-2\varepsilon)\,(b + \varepsilon c)} ;$$

these strategies are partners. These conditions describe a line segment in strategy space with endpoints

- Generous Tit-for-Tat, $\mathrm{GTFT} = \left(1,\ 1 - \frac{c}{(1-2\varepsilon)b},\ 1,\ 1 - \frac{c}{(1-2\varepsilon)b}\right)$, and
- Stochastic Firm-but-Fair, $\mathrm{SFBF} = \left(1,\ 0,\ 1,\ \frac{(1-2\varepsilon)b - c}{(1-2\varepsilon)(b + \varepsilon c)}\right)$.

Consequences:

- each of these partners reciprocates a co-player's cooperation ($q_{CC} = q_{DC} = 1$) and cooperates with a precisely tuned probability after the co-player defects;
- none of these partners is deterministic;
- SFBF, the endpoint with $q_{CD} = 0$, is the only strategy that is deterministic except that it randomizes after mutual defection and is a Nash equilibrium;
- each of these partners can be neutrally invaded by strategies with $q_{CC} = q_{DC} = 1$, such as ALLC and TFT, so cooperation may be less robust than in the simultaneous game.

## Depends on

- [Markov chain and payoffs of the alternating game](markov-chain-and-payoffs-of-the-alternating-game.md)
- [Reactive reduction in the alternating game](reactive-reduction-in-the-alternating-game.md)
- [Deterministic reactive best responses](deterministic-reactive-best-responses.md)
- [Nash criterion for alternating memory-one games](nash-criterion-for-alternating-memory-one-games.md)
- [Nash equilibria of memory-one strategies in the alternating game](nash-equilibria-of-memory-one-strategies-in-alternating-games.md)

## Remarks

The bound $0 < \varepsilon < 1/2$ is that of the Supplementary Information (Supplementary Note 2, "Alternating games with implementation errors": errors occur "with $0 < \epsilon < \frac{1}{2}$"), where the effective strategies lie in $[\varepsilon, 1-\varepsilon]^4$; the main text leaves it implicit, in calling $\varepsilon$ the probability of a mistake and in placing a player's effective cooperation probability "between $\varepsilon$ and $1 - \varepsilon$" (Results, "Model description").

The definition of partners is the source's (Supplementary Note 2, before Theorem 3): "We call a memory-1 strategy q self-cooperative if it yields the mutual cooperation payoff against itself as errors become rare, $\epsilon \to 0$ (in particular, it must satisfy $q_{CC} = 1$). … Partners are again those Nash equilibria that are self-cooperative".

Their Theorem 3 calls the strategies with the conditions above the partners: "It is a partner if and only if" they hold (Supplementary Note 2, Theorem 3, condition (34)). Its proof derives the conditions only for strategies with $q_{CC} = q_{DC} = 1$, and for a Nash equilibrium whose reactive marginalization is fully stochastic concludes only that it is an equalizer (Supplementary Note 4, proof of Theorem 3, cases (ii) and (i)). The "only if" fails; see the Expansion.

## Proof sketch

With $\varepsilon > 0$ every effective strategy is fully stochastic, so the stationary distribution is unique, and strategies with $q_{CC} = 1$ no longer earn $b - c$ against each other; they differ in how fast they restore cooperation after an error and in how much they gain from the co-player's mistakes. The deviations to ALLC and TFT, automatically neutral without errors, now give binding constraints, and the last condition is exactly the requirement that neither has a selective advantage against $q$; the deviation to ALLD gives the bound on $q_{CD}$. Setting $q_{CD}$ to its upper bound gives GTFT (substituting into the $q_{DD}$ formula returns the same value), and $q_{CD} = 0$ gives SFBF. The SFBF entry $q_{DD}$ is positive exactly when $(1-2\varepsilon)b > c$, which is the error threshold.

## Expansion

Derived here, not stated in the source: the statement needs both the bound on $\varepsilon$ and the source's definition of partners, and its characterization needs the restriction to $q_{CC} = q_{DC} = 1$. For $\varepsilon \ge 1/2$, ALLC is a self-cooperative Nash equilibrium: against ALLC a player earns $(1-\varepsilon)b$ minus $c$ times its own effective cooperation rate, which is at least $1 - \varepsilon$, ALLC's own, when $\varepsilon \ge 1/2$; and at $\varepsilon = 1/2$ the formulas above divide by $1 - 2\varepsilon = 0$. With $b = 3c$, TFT $= (1, 0, 1, 0)$ is a Nash equilibrium at the threshold $\varepsilon = \frac12\big(1 - \frac cb\big) = \frac13$, and the equalizer $\big(1, \frac78, \frac18, 0\big)$ is one at $\varepsilon = \frac1{10}$; both cooperate forever in the absence of errors, but neither is self-cooperative, since each earns $(b - c)/2$ against itself as $\varepsilon \to 0$, and the equalizer has $q_{DC} = \frac18$.

Not every partner has $q_{CC} = q_{DC} = 1$ (derived here, not stated in the source). With $b = 3$, $c = 1$ and $\varepsilon = \frac1{10}$, below the threshold $\frac13$, the strategy $q = \big(1, \frac58, \frac78, \frac12\big)$ is an equalizer: ALLD, ATFT, TFT and ALLC each earn $\frac53$ against it, as $q$ does against itself, so $q$ is a Nash equilibrium. It is self-cooperative: without errors, play between two copies of $q$ is absorbed in mutual cooperation from every outcome, as $q_{CC} = 1$ and $q_{DC}, q_{DD} > 0$, and its payoff against itself is $\frac{1000}{501}$ at $\varepsilon = 10^{-3}$ and tends to $b - c = 2$. So $q$ is a partner, with $q_{DC} = \frac78 \ne 1$.

## Sources

- P. S. Park, M. A. Nowak, C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022) 737, Results ("Model description"; "Equilibria in alternating games with errors", Eqs. (5)–(7)) and Fig. 2, and Supplementary Information, Supplementary Note 2 ("Alternating games with implementation errors", Theorem 3 with the definitions before it and remark (b) after it) and Supplementary Note 4 (proof of Theorem 3), <https://doi.org/10.1038/s41467-022-28336-2> (PMC8825791).
