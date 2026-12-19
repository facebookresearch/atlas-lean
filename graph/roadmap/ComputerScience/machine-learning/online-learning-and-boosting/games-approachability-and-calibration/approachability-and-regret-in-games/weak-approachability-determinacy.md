# Vieille's weak approachability theorem

In repeated games with vector payoffs, every closed set is either weakly approachable by the decision maker or weakly excludable by the opponent, unlike Blackwell's strong approachability.

**Theorem (Vieille's weak approachability).** Let $A$ and $B$ be finite action sets and $g : A \times B \to \mathbb{R}^k$ a vector payoff. In the $n$-stage game, player 1 chooses $a_m$ and player 2 chooses $b_m$ at stages $m = 1, \dots, n$, both observing past actions, and the average payoff is $\bar g_n = \frac1n \sum_{m=1}^{n} g(a_m, b_m)$. For a closed set $D \subseteq \mathbb{R}^k$, say that $D$ is weakly approachable by player 1 if for every $\varepsilon > 0$ there is $N$ such that for every $n \ge N$ player 1 has a strategy $\sigma_n$ in the $n$-stage game with

$$
\mathbb{E}_{\sigma_n, \tau} \bigl[ \operatorname{dist}( \bar g_n, D ) \bigr] \le \varepsilon \quad \text{for every strategy } \tau \text{ of player 2},
$$

and define weak approachability by player 2 in the same way with the roles exchanged. A closed set $C$ is weakly excludable by player 2 if for some $\delta > 0$ the closed set

$$
C^{\delta} = \{ z \in \mathbb{R}^k : \operatorname{dist}(z, C) \ge \delta \}
$$

is weakly approachable by player 2. Then every closed set $C \subseteq \mathbb{R}^k$ is either weakly approachable by player 1 or weakly excludable by player 2, and not both.

## Expansion

The proof associates with $C$ a differential game on $[0, 1]$ in which the state is the running average payoff, shows that this differential game has a value by the Isaacs condition for the bilinear dynamics, and identifies weak approachability by player 1 (resp. weak approachability of some $C^\delta$ by player 2) with the value being zero (resp. positive), using a discretization argument linking $n$-stage strategies with feedback strategies of the differential game. Both notions put the expectation outside the distance, so they agree with each other for nonconvex sets as well; the two alternatives are exclusive because the expected distances to $C$ and to $C^\delta$ cannot both be small. Pages needed: weak approachability and excludability, the associated differential game and its value, the discretization correspondence between repeated and differential games, and the dichotomy from the value.

## Depends on

- [Necessity in Blackwell's theorem: failure of the response condition gives a uniform distance gap](../blackwell-necessity-nonapproachability.md)

## Proof depends on

- [Necessity in Blackwell's theorem: failure of the response condition gives a uniform distance gap](../blackwell-necessity-nonapproachability.md)

## Sources

- N. Vieille, *Weak approachability*, Mathematics of Operations Research 17(4), 781-791, 1992, main theorem (determinacy of weak approachability). <https://doi.org/10.1287/moor.17.4.781>
