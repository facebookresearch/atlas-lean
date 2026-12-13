# Introspection dynamics for players with different memory spaces

**Strategy spaces.** In the infinitely repeated donation game with benefit $b$ and cost $c$, a memory-one strategy is a vector $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}) \in [0, 1]^4$, where $p_{ij}$ is the probability of cooperating after a round in which the focal player played $i$ and the co-player played $j$. Three nested memory spaces are compared (Schmid et al. 2022, eqs. (10)–(12), as their text describes them):

- memory-one strategies $M = [0, 1]^4$;
- reactive strategies $R = \{p \in M : p_{CC} = p_{DC},\ p_{CD} = p_{DD}\}$, which condition only on the co-player's last move;
- unconditional strategies $U = \{p \in M : p_{CC} = p_{CD} = p_{DC} = p_{DD}\}$.

The uniform distribution on $M$ is the product of four uniform distributions on $[0, 1]$; on $R$ it is the image of the uniform distribution on $[0, 1]^2$ under $(x, y) \mapsto (x, y, x, y)$, and on $U$ the image of the uniform distribution on $[0, 1]$ under $x \mapsto (x, x, x, x)$.

**Payoffs.** A state is a pair $(p_1, p_2)$ of vectors of $\mathbb{R}^4$, indexed as memory-one strategies. Player $i$'s payoff in the state $(p_1, p_2)$ is the [Press–Dyson determinant ratio](../../../zero-determinant-strategies-in-iterated-games/dot-product-eq-div-pd-det.md) $\pi_i = D(p_1, p_2, \Pi_i)/D(p_1, p_2, \mathbf 1)$ (eqs. (15)–(16)), with $\Pi_1 = (b - c, -c, b, 0)$ and $\Pi_2 = (b - c, b, -c, 0)$, taken to be $0$ where $D(p_1, p_2, \mathbf 1) = 0$.

**Introspection dynamics** (eqs. (5)–(6)). For real $b$, $c$, $\beta$ and memory spaces $S_1, S_2 \in \{M, R, U\}$ (possibly different) of the two players, introspection dynamics is the Markov kernel on states that, from $(p_1, p_2)$, chooses a player $i$ with probability $1/2$, draws an alternative $p_i'$ from the uniform distribution on $S_i$, and replaces $p_i$ by $p_i'$ with probability

$$\varrho = \frac{1}{1 + e^{-\beta(\pi_i' - \pi_i)}},$$

and otherwise stays, where $\pi_i$ and $\pi_i'$ are player $i$'s payoffs before and after the replacement; $\beta$ is the strength of selection. Along a path $\omega$ of states, player $i$'s time-averaged payoff over $T$ steps is

$$\bar\pi_i = \frac{1}{T} \sum_{t = 1}^{T} \pi_i(\omega(t)).$$

For a $3 \times 3$ real matrix $A = (\bar\pi_{S_k S_l})$ of payoffs of the memory spaces against each other, the fitness of memory-space frequencies $x$ is $f = A x$, and the memory spaces evolve by the [replicator equation](../../../replicator-dynamics/is-solution.md) $\dot x_{S_k} = x_{S_k}(f_{S_k} - \bar f)$ for $t \ge 0$, started on the simplex (eqs. (21)–(24)).

## Related topics

- [The Press–Dyson payoff on primitive chains](../payoff-eq-dot-product-of-is-primitive.md): for strategies $p_1, p_2 \in [0, 1]^4$ whose outcome chain (the [Markov matrix](../../../zero-determinant-strategies-in-iterated-games/markov-matrix.md) on the outcomes $CC, CD, DC, DD$) is primitive, $\pi_i = v \cdot \Pi_i$ for a stationary distribution $v$ of that chain (eqs. (13)–(14)).

## Sources

- L. Schmid, C. Hilbe, K. Chatterjee and M. A. Nowak, "Direct reciprocity between individuals that use different strategy spaces", PLoS Computational Biology 18 (2022), e1010149, Results (eqs. (5)–(6), Tables 1–3) and Methods (eqs. (9)–(24)), <https://doi.org/10.1371/journal.pcbi.1010149>, PMCID PMC9197081.
