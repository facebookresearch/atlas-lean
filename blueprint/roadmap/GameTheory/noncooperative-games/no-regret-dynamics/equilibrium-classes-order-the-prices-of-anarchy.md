# Equilibrium classes order the prices of anarchy

Consider a cost game with a finite set $I$ of players, finite nonempty strategy sets $S_i$ and costs $c_i$ on the profiles $s = (s_i)_{i \in I}$, with social cost $C(s) = \sum_{i} c_i(s)$ and optimal social cost $\mathrm{OPT} = \min_s C(s)$, and suppose $\mathrm{OPT} > 0$. For a set $E$ of functions on profiles, a number $\rho$ is the *price of anarchy* of $E$ if every member of $E$ is a probability distribution on profiles and $\rho \cdot \mathrm{OPT}$ is the least upper bound of the expected social costs $\sum_s \sigma(s)\, C(s)$, $\sigma \in E$. The classes are the pure Nash equilibria (profiles at which no player lowers its cost by changing only its own strategy), as point masses; the mixed Nash equilibria of the payoffs $u_i = -c_i$, as the product distributions of their mixed strategies; the correlated equilibria, the distributions $\sigma$ with $\sum_{s : s_i = j} \sigma(s) \bigl(c_i(s) - c_i(k, s_{-i})\bigr) \le 0$ for every player $i$ and strategies $j, k$ of $i$; and the coarse correlated equilibria, the distributions $\sigma$ with $\sum_s \sigma(s)\, c_i(s) \le \sum_s \sigma(s)\, c_i(a, s_{-i})$ for every player $i$ and strategy $a$ of $i$.

Then the mixed Nash, correlated and coarse correlated equilibria have prices of anarchy $\mathrm{PoA}_{\mathrm{mixed}}$, $\mathrm{PoA}_{\mathrm{CE}}$ and $\mathrm{PoA}_{\mathrm{CCE}}$ with $1 \le \mathrm{PoA}_{\mathrm{mixed}} \le \mathrm{PoA}_{\mathrm{CE}} \le \mathrm{PoA}_{\mathrm{CCE}}$. If the game has a pure Nash equilibrium, the pure Nash equilibria have a price of anarchy $\mathrm{PoA}_{\mathrm{pure}} \le \mathrm{PoA}_{\mathrm{mixed}}$. If the game is $(\lambda, \mu)$-smooth, that is, $\sum_i c_i(t_i, s_{-i}) \le \lambda\, C(t) + \mu\, C(s)$ for all profiles $s$ and $t$, with $\mu < 1$, then $\mathrm{PoA}_{\mathrm{CCE}} \le \lambda / (1 - \mu)$.

## Remarks

In the source (Roughgarden, Section 1), the price of anarchy of a game is the ratio between the largest cost of an equilibrium and the cost of an optimal outcome, and Figure 1 nests the pure Nash equilibria (Section 1, Eq. (1)) and the mixed Nash, correlated and coarse correlated equilibria that Section 3.1 defines; a cost-minimization game is $(\lambda, \mu)$-smooth when $\sum_i C_i(s^*_i, s_{-i}) \le \lambda \cdot C(s^*) + \mu \cdot C(s)$ for every two outcomes (Definition 2.1), and the extension theorem bounds the expected cost of every coarse correlated equilibrium by the game's robust price of anarchy (Definition 2.2), the best bound $\lambda / (1 - \mu)$ a smoothness argument gives, times the cost of every outcome (Theorem 3.2). The mixed class is nonempty by Nash's theorem (cited in Section 3.1), so the correlated and coarse correlated classes are nonempty too, and by the chain each of these prices of anarchy is at most $\lambda / (1 - \mu)$ in a smooth game with $\mu < 1$.

## Proof

The expected social cost of a distribution lies between $\mathrm{OPT}$ and $\max_s C(s)$, so each nonempty class has a price of anarchy, and it is at least $1$.
A pure Nash equilibrium, as a point mass, is a mixed Nash equilibrium; a mixed Nash equilibrium, as the product distribution of its strategies, is a
correlated equilibrium; and every correlated equilibrium is a coarse correlated equilibrium. Each class is contained in the next with the same expected
social cost; the mixed class is nonempty by Nash's theorem, so all later classes are nonempty, and a supremum over a larger set is at least as
large. The extension theorem with $\varepsilon = 0$ and $t$ an optimal profile bounds the expected social cost of every coarse correlated equilibrium by
$\lambda / (1 - \mu)$ times $\mathrm{OPT}$.

## Depends on

- [Price of anarchy and price of stability](remaining-clauses-of-social-cost-price-of-anarchy-and-stabil.md)
- [Smooth game](is-smooth.md)

## Proof depends on

- [Nash's theorem](../nash-s-theorem/exists-is-mixed-nash.md)
- [Mixed Nash equilibria are correlated equilibria](../correlated-equilibria/is-correlated-eq-product-dist-of-is-mixe.md)
- [Correlated equilibria are coarse correlated equilibria](../correlated-equilibria/is-coarse-correlated-eq.md)
- [Extension theorem for coarse correlated equilibria](expected-social-cost-le.md)

## Sources

- T. Roughgarden, *Intrinsic robustness of the price of anarchy*, Journal of the ACM 62(5) (2015), <https://doi.org/10.1145/2806883>: Section 1 and Figure 1 (the price of anarchy, pure Nash equilibria (Eq. (1)) and the nested equilibrium concepts), Definitions 2.1 and 2.2 (smooth games and the robust price of anarchy), Section 3.1 (mixed Nash, correlated and coarse correlated equilibria) and Theorem 3.2 (the extension theorem); numbering of the author's copy of 14 July 2015, <https://timroughgarden.org/papers/robust.pdf>.
