# R-max value gap for the induced game

Let $M$ be a fixed-sum two-player stochastic game with finite nonempty state and action sets $S$ and $A$, both players using $A$, and payoffs in $[0,R_{\max}]$ with $R_{\max}>0$. Let $L \subseteq S\times A\times A$ be the unknown entries. Use the induced game $M_L$ of the R-max algorithm: an entry in $L$ pays $(R_{\max},0)$ immediately and leads surely to a new absorbing state with that same payoff pair. All other original entries keep their payoffs and transition probabilities. The game $M_L$ need not be fixed-sum, since an entry in $L$ pays $(R_{\max},0)$ whatever the constant sum of its stage game. The values $U_G$ below average only the first player's payoffs, as the linked $T$-step value does, but the policies observe histories that record both players' payoffs, so the law of play also depends on the second player's payoffs. Before the first entry in $L$, the games $M$ and $M_L$ give the same payoff pairs and transition probabilities.

Fix $s\in S$ and a positive integer $T$. Write $U_G(s,\pi,\rho,T)$ for the first player's expected average payoff over $T$ stages in game $G$ from $s$ under policies $\pi$ and $\rho$. Suppose that some first-player policy maximizes $\min_{\rho'} U_{M_L}(s,\pi,\rho',T)$ over $\pi$, and let $\pi_L$ be any such R-max policy. Take any adversary policy $\rho$ in $M$ and extend it arbitrarily to histories containing the new state. In $M$ use the restriction of $\pi_L$ to histories of original states.

**Lemma.** With $p_L(s,\pi_L,\rho,T)$ the probability in $M$ of playing at least one entry in $L$ during these $T$ stages,

$$\left|U_M(s,\pi_L,\rho,T)-U_{M_L}(s,\pi_L,\rho,T)\right|
\le R_{\max}\,p_L(s,\pi_L,\rho,T).$$

## Depends on

- [Fixed-sum two-player stochastic game](../../fixed-sum-stochastic-game.md)
- [History of a fixed-sum stochastic game](../../history.md)
- [Policy in a fixed-sum stochastic game](../../policy.md)
- [T-step value of a policy pair in a fixed-sum stochastic game](../../average-value.md)
- [Guaranteed T-step value in a fixed-sum stochastic game](../../guaranteed-value.md)
- [R-max algorithm](../r-max-algorithm.md)
- [Probability of playing an unknown entry](unknown-entry-probability.md)

## Proof depends on

None.

## Sources

- R. I. Brafman and M. Tennenholtz, [*R-max: A General Polynomial Time Algorithm for Near-Optimal Reinforcement Learning*](https://www.jmlr.org/papers/volume3/brafman02a/brafman02a.pdf), *Journal of Machine Learning Research* 3 (2002), §2.1, pp. 216–217 (payoffs and values), §3, p. 219 (planning horizon), and §4, pp. 222–224 (Definition 5, the R-max policy and the absolute difference bound in the proof of Lemma 6).
