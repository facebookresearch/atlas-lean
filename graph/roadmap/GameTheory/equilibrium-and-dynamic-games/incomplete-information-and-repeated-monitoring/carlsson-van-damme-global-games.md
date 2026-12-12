# Carlsson–van Damme global games equilibrium selection theorem

In a global game the payoffs of a $2\times 2$ game are drawn at random from a rich class of games, and each player observes the drawn game with a small amount of independent noise. Carlsson and van Damme (1993) showed that, when the class contains games in which each action of the selected equilibrium is strictly dominant and the noise vanishes, iterated elimination of strictly dominated strategies leaves only strategies that play the risk-dominant equilibrium of the observed game. Strategic uncertainty thus selects a unique equilibrium in games that have two strict equilibria under complete information.

## Statement

**Games and risk dominance.** In a two-player game in which player $i\in\lbrace 1,2\rbrace$ chooses between actions $a_i$ and $b_i$, identify a game with its payoff vector $g=(g_i(c))_{i\in\lbrace 1,2\rbrace,c\in\lbrace a_1,b_1\rbrace\times\lbrace a_2,b_2\rbrace}\in\mathbb{R}^8$. If $(a_1,a_2)$ and $(b_1,b_2)$ are both strict Nash equilibria of $g$, then $(a_1,a_2)$ strictly risk-dominates $(b_1,b_2)$ if

$$
\big(g_1(a_1,a_2)-g_1(b_1,a_2)\big)\big(g_2(a_1,a_2)-g_2(a_1,b_2)\big)\gt\big(g_1(b_1,b_2)-g_1(a_1,b_2)\big)\big(g_2(b_1,b_2)-g_2(b_1,a_2)\big).
$$

**Global game.** Let $\mathcal{U}\subseteq\mathbb{R}^8$ be a bounded open connected set. In the global game $G(\varepsilon)$, a game $g$ is drawn from a probability distribution whose density is zero outside $\mathcal{U}$ and is strictly positive, bounded and continuously differentiable on $\mathcal{U}$; each player $i$ observes $x_i=g+\varepsilon e_i$, where $e_1$ and $e_2$ are independent of each other and of $g$ and have continuous densities with bounded supports; the players then choose actions simultaneously and receive the payoffs of the drawn game $g$. A strategy of player $i$ is a measurable map from observations $x_i$ to $\lbrace a_i,b_i\rbrace$.

**Theorem.** Let $g^{\ast}\in\mathcal{U}$ have the two strict Nash equilibria $(a_1,a_2)$ and $(b_1,b_2)$, with $(a_1,a_2)$ strictly risk-dominating $(b_1,b_2)$. Suppose there is a continuous path in $\mathcal{U}$ from $g^{\ast}$ to a game in which $a_1$ and $a_2$ are strictly dominant actions, such that every game on the path has $(a_1,a_2)$ as a strict Nash equilibrium and either has $(a_1,a_2)$ as its unique Nash equilibrium or satisfies the risk-dominance inequality $\big(g_1(a_1,a_2)-g_1(b_1,a_2)\big)\big(g_2(a_1,a_2)-g_2(a_1,b_2)\big)\gt\big(g_1(b_1,b_2)-g_1(a_1,b_2)\big)\big(g_2(b_1,b_2)-g_2(b_1,a_2)\big)$ (permitting passage across the boundary where $(b_1,b_2)$ ceases to be strict). Then there is $\bar\varepsilon\gt 0$ such that for every $\varepsilon\in(0,\bar\varepsilon)$, every strategy of player $i$ that survives iterated elimination of strictly dominated strategies in $G(\varepsilon)$ chooses $a_i$ at the observation $x_i=g^{\ast}$.

## Depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Proof depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)

## Expansion

- Dominance regions: near a game in which $a_i$ is strictly dominant, observing $x_i$ makes $a_i$ strictly dominant in $G(\varepsilon)$ for small $\varepsilon$, whatever the other player does.
- Contagion along the path: if the opponent plays $a_j$ at all observations in a region, then for small noise a player whose observation lies near the boundary of the region assigns probability close to one-half or more to the opponent observing a point inside it, and this makes $a_i$ strictly better at observations of games where $(a_1,a_2)$ is risk-dominant.
- Formalize the step with the conditional distribution of the opponent's observation given one's own as $\varepsilon\to 0$, which becomes symmetric around one's own observation and makes the risk-dominance inequality the relevant comparison.
- Compactness of the path and openness of the risk-dominance condition let the contagion argument proceed in finitely many steps from the dominance region to $g^{\ast}$, giving the bound $\bar\varepsilon$.

## Sources

- Hans Carlsson and Eric van Damme, "Global Games and Equilibrium Selection", *Econometrica* 61(5):989–1018, 1993, [doi:10.2307/2951491](https://doi.org/10.2307/2951491).
