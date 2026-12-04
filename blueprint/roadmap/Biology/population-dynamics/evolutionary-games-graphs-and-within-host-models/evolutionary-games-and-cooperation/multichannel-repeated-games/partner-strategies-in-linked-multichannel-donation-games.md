# Partner strategies in linked multichannel donation games

Two players interact repeatedly in $m$ independent donation games played in parallel. In game $k$, cooperation means paying a cost $c_k > 0$ to give the co-player a benefit $b_k > c_k$, so the one-round payoffs are $R_k = b_k - c_k$, $S_k = -c_k$, $T_k = b_k$, $P_k = 0$; a player's payoff is the sum of the limiting average payoffs over the $m$ games, and errors occur with a small probability $\varepsilon$: a player misimplements her intended action with probability $\varepsilon$, and a strategy is *self-cooperative* in a game when two players using it cooperate there at a rate tending to $1$ as $\varepsilon \to 0$.

A **reactive** strategy conditions only on the co-player's actions in the previous round. In the *unlinked* case the strategy set is $\mathcal R_U = \{(p^k_{a_k}) : p^k_{a_k} \in [0,1]\}$, where $p^k_{a_k}$ is the cooperation probability in game $k$ given the co-player's last action $a_k \in \{C,D\}$ in *that* game. In the *linked* case it is $\mathcal R_L = \{(p^k_{\mathbf a}) : \mathbf a \in \{C,D\}^m\}$, conditioning on the co-player's whole last action profile; $\mathcal R_U \subseteq \mathcal R_L$, identifying $\mathbf p \in \mathcal R_U$ with the linked strategy $p^k_{\mathbf a} = p^k_{a_k}$, and the inclusion is strict for $m \ge 2$.

Call a strategy a **partner** if it is a Nash equilibrium against every strategy, of any complexity, and is self-cooperative in every game. With the indicator $e^k_{\mathbf a} = 1$ exactly when the $k$-th entry of $\mathbf a$ is $C$:

- a self-cooperative $\mathbf p \in \mathcal R_L$ is a partner **iff** $\displaystyle \sum_{k=1}^{m} b_k\bigl(1 - p^k_{\mathbf a}\bigr) \;\ge\; \sum_{k=1}^{m} c_k \bigl(1 - e^k_{\mathbf a}\bigr)$ for every $\mathbf a \in \{C,D\}^m$;
- a self-cooperative $\mathbf p \in \mathcal R_U$ is a partner **iff** $p^k_D \le 1 - c_k/b_k$ for every game $k$.

For $m = 2$, a self-cooperative $\mathbf p \in \mathcal R_L$ has $p^1_{CC} = p^2_{CC} = 1$, and it is a partner if and only if the three weighted averages satisfy

$$\frac{b_1 p^1_{DC} + b_2 p^2_{DC}}{b_1 + b_2} \le 1 - \frac{c_1}{b_1+b_2}, \quad \frac{b_1 p^1_{CD} + b_2 p^2_{CD}}{b_1+b_2} \le 1 - \frac{c_2}{b_1+b_2}, \quad \frac{b_1 p^1_{DD} + b_2 p^2_{DD}}{b_1+b_2} \le 1 - \frac{c_1+c_2}{b_1+b_2} .$$

The unlinked conditions bind game by game, the linked conditions only on a benefit-weighted average, so a linked player may be more forgiving in one game by being less forgiving in another, and, for $m \ge 2$, the set of cooperation-sustaining strategies is strictly larger.

## Remarks

The analogous characterizations hold for the other two equilibrium classes: a self-defective $\mathbf p \in \mathcal R_L$ is a *defector* iff $\sum_k b_k p^k_{\mathbf a} \le \sum_k c_k e^k_{\mathbf a}$ for all $\mathbf a$, and a strategy self-cooperative in game $k$ but self-defective elsewhere is a *game-$k$ semi-partner* iff $b_k(1 - p^k_{\mathbf a}) - c_k(1 - e^k_{\mathbf a}) \ge \sum_{l \ne k} b_l p^l_{\mathbf a} - \sum_{l\ne k} c_l e^l_{\mathbf a}$ for all $\mathbf a$. Supplementary Note 2 says that for one game the two strategy spaces coincide (the first example after Eq. (6)), and it gives $\mathcal R_U$ the dimension $2m$ and $\mathcal R_L$ the dimension $m \cdot 2^m$; the main text states the strict inclusion of strategy spaces for its two games (after Eq. (3)). Why the strict comparisons of the statement need $m \ge 2$ is in the Expansion. With $m = 1$ the linked and unlinked conditions coincide and both reduce to $p_D \le 1 - c/b$, the maximum forgiveness of Generous Tit-for-Tat, so the classical repeated-game characterization is the special case of one channel. Under random strategy exploration the measure of partner strategies is larger in the linked case, especially when the games differ in benefit, while semi-partners and defectors become rarer; this is the mechanism behind the simulated increase in cooperation under linkage, in which evolving strategies reduce cooperation in *both* games after a defection in either — Linked Tit-for-Tat.

## Expansion

The following is derived here, not stated in the source, from Supplementary Note 2. For $m = 1$ an action profile $\mathbf a \in \{C,D\}^1$ is its one entry $a_1$, so every $\mathbf p \in \mathcal R_L$ is the unlinked strategy with $p^1_{a_1} = p^1_{\mathbf a}$: $\mathcal R_U = \mathcal R_L$, and the two sets of partners are equal. Neither strict comparison of the statement holds for one game. For $m \ge 2$ the inclusion of strategy spaces is strict, as $\mathcal R_U$ has dimension $2m$ and $\mathcal R_L$ has dimension $m \cdot 2^m > 2m$.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak, C. Hilbe, "Evolving cooperation in multichannel games", *Nature Communications* 11 (2020), 3885, <https://doi.org/10.1038/s41467-020-17730-3> (PMC7403149). Results, "Characterization of partners, semi-partners, and defectors", Equations (4)–(5); Methods, "Analytical results for reactive strategies", Equations (6)–(7) and Propositions 1–4; Supplementary Information, Supplementary Note 2, Equations (6)–(9) and the examples after Equation (6), and Supplementary Note 3, the Definition, Proposition 1 and Equation (28).
