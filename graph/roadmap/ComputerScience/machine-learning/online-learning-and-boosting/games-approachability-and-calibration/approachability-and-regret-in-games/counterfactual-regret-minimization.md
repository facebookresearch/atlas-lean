# Counterfactual regret minimization converges to Nash equilibrium

Counterfactual regret minimization bounds a player's regret in an extensive-form game by the sum of local counterfactual regrets at its information sets, so regret matching at each information set drives the realization-weighted average strategies to a Nash equilibrium.

**Theorem (counterfactual regret minimization).** Consider a finite two-player zero-sum extensive-form game with perfect recall and chance, with information sets $\mathcal{I}_i$ of player $i$, action sets $A(I)$ and payoffs of player $i$ in an interval of length $\Delta_{u,i}$. For a behavioral strategy profile $\sigma$, let $\pi^\sigma(h)$ be the probability of reaching history $h$, $\pi^\sigma_i(h)$ the contribution of player $i$'s own actions, and $\pi^\sigma_{-i}(h)$ the contribution of chance and the other player, so $\pi^\sigma = \pi^\sigma_i \pi^\sigma_{-i}$; for an information set $I$ put $\pi^\sigma_{-i}(I) = \sum_{h \in I} \pi^\sigma_{-i}(h)$. When $\pi^\sigma_{-i}(I) > 0$, the counterfactual utility

$$
u_i(\sigma, I) = \frac{\sum_{h \in I, \, z \in Z} \pi^\sigma_{-i}(h) \, \pi^\sigma(h, z) \, u_i(z)}{\pi^\sigma_{-i}(I)}
$$

is the expected payoff given that $I$ is reached and player $i$ plays to reach it, where $Z$ is the set of terminal histories and $\pi^\sigma(h, z)$ is the probability of going from $h$ to $z$; it is normalized, so chance and opponent reach enter once below. For profiles $\sigma^1, \dots, \sigma^T$ the immediate counterfactual regret is

$$
R^{T}_{i, \mathrm{imm}}(I) = \frac1T \max_{a \in A(I)} \sum_{t=1}^{T} \pi^{\sigma^t}_{-i}(I) \bigl( u_i(\sigma^t|_{I \to a}, I) - u_i(\sigma^t, I) \bigr),
$$

with the convention that a term with $\pi^{\sigma^t}_{-i}(I) = 0$ is zero. Let $\bar\sigma^T_i$ be the average strategy, defined at each $I$ with $\sum_t \pi^{\sigma^t}_i(I) > 0$ by

$$
\bar\sigma^T_i(I)(a) = \frac{\sum_{t=1}^T \pi^{\sigma^t}_i(I) \, \sigma^t(I)(a)}{\sum_{t=1}^T \pi^{\sigma^t}_i(I)} ,
$$

and arbitrarily where the denominator vanishes; it realizes the average of the sequence-form strategies of $\sigma^1_i, \dots, \sigma^T_i$. Then:

1. the average overall regret of player $i$ satisfies $R^{T}_{i} \le \sum_{I \in \mathcal{I}_i} \max\bigl( R^{T}_{i, \mathrm{imm}}(I), 0 \bigr)$;
2. if player $i$ chooses $\sigma^{t+1}(I)$ by regret matching on the cumulative counterfactual regrets at every $I$, then $R^{T}_{i, \mathrm{imm}}(I) \le \Delta_{u,i} \sqrt{|A(I)|} / \sqrt{T}$, hence $R^{T}_{i} \le \Delta_{u,i} |\mathcal{I}_i| \sqrt{\max_I |A(I)|} / \sqrt T$;
3. if both players' average overall regrets are at most $\varepsilon$, then $(\bar\sigma^T_1, \bar\sigma^T_2)$ is a $2\varepsilon$-Nash equilibrium.

## Expansion

The decomposition uses perfect recall to write the full regret at an information set as its immediate counterfactual regret plus the counterfactually weighted regrets of its successor information sets, and inducts from the leaves. Regret matching is a Blackwell-approachability strategy for the nonpositive orthant in each local game, giving the $\sqrt{|A(I)|/T}$ rate. Item 3 needs the own-reach weighting: averaging behavioral strategies with equal weights would in general induce a different distribution over terminal histories than the average of the profiles. Pages needed: counterfactual reach probabilities and utilities, the sequence form and its equivalence with behavioral strategies under perfect recall, the recursive regret decomposition, the regret-matching bound, and the folk theorem linking average regret to approximate Nash equilibria in zero-sum games.

## Depends on

- [No-regret dynamics give approximate saddle points](../../no-regret-dynamics-give-approximate-saddle-point/no-regret-approx-saddle.md)

## Proof depends on

- [No-regret dynamics give approximate saddle points](../../no-regret-dynamics-give-approximate-saddle-point/no-regret-approx-saddle.md)

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with incomplete information*, Advances in Neural Information Processing Systems 20 (NeurIPS 2007), 1729-1736, 2007, Theorems 2, 3 and 4 and the average-strategy definition. [papers.neurips.cc](https://papers.neurips.cc/paper/3306-regret-minimization-in-games-with-incomplete-information.pdf)
