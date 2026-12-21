# Aggregate trade flows, profits and entry with variable markups

In the [monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md), under the choke-price assumption A1 and the Pareto assumption A2, let $Q_j$ and $P_j$ be the aggregate demand shifters of country $j$ at its prices and income per capita $y_j$, write $c_{ij} = w_i \tau_{ij}$ and $z^*_{ij} = c_{ij}/P_j$, so that a firm of country $i$ with productivity $z$ sells in country $j$ exactly when $z \ge z^*_{ij}$. A firm with marginal cost $c$ and relative efficiency $v = P_j/c \ge 1$ in country $j$ has sales $x(c, v, Q_j, L_j) = L_j Q_j \, c \, \mu(v) D(\mu(v)/v)$ there and gross profits $\bigl((\mu(v) - 1)/\mu(v)\bigr) \, x(c, v, Q_j, L_j)$. Let $X_{ij}$ and $\Pi_{ij}$ be the total sales and the total gross profits (before entry costs) of the firms of country $i$ in country $j$, $E_j = \sum_k X_{kj}$ the total expenditure of country $j$, $\lambda_{ij} = X_{ij}/E_j$, and $y_i$ the income per capita of country $i$: wages plus profits net of entry costs, divided by $L_i$. Let

$$\chi = \theta \int_1^\infty \frac{\mu(v)}{v} D\Bigl(\frac{\mu(v)}{v}\Bigr) v^{-\theta-1} \, dv, \qquad \pi = \theta \int_1^\infty (\mu(v) - 1) D\Bigl(\frac{\mu(v)}{v}\Bigr) v^{-\theta-2} \, dv, \qquad \zeta = \pi/\chi.$$

Consider a trade equilibrium: every firm charges its monopoly price in every market; the measure of firms is $N_i = \bar N_i$ under restricted entry and satisfies $\sum_j \Pi_{ij} = w_i F_i N_i$ under free entry; and wages clear labor markets, $w_i L_i = \sum_j X_{ij} - \sum_j \Pi_{ij}$ under restricted entry and $w_i L_i = \sum_j X_{ij} - \sum_j \Pi_{ij} + w_i F_i N_i$ under free entry. Assume that $b_i < z^*_{ij}$ for all $i, j$ (in every market, the least productive firms of every country stay out) and that $\chi$ is finite.

**Theorem.** Then $\chi > 0$, $\zeta \in (0, 1)$, and for all $i, j$:

1. $X_{ij} = \chi \, N_i b_i^{\theta} c_{ij}^{-\theta} L_j Q_j P_j^{1+\theta}$ and $\Pi_{ij} = \zeta X_{ij}$;
2. the trade shares satisfy the gravity equation

    $$\lambda_{ij} = \frac{N_i b_i^{\theta} c_{ij}^{-\theta}}{\sum_k N_k b_k^{\theta} c_{kj}^{-\theta}};$$

3. $N_i = \bar N_i$ under restricted entry and $N_i = \zeta L_i/F_i$ under free entry, so that in both cases $N_i$ does not depend on the trade costs $\tau$;
4. $w_i L_i = (1 - \zeta) \sum_j X_{ij}$ and $y_i = w_i/(1 - \zeta)$ under restricted entry, and $w_i L_i = \sum_j X_{ij}$ and $y_i = w_i$ under free entry.

## Depends on

- [Monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md)

## Proof depends on

None.

## Sources

- C. Arkolakis, A. Costinot, D. Donaldson and A. Rodríguez-Clare, "The elusive pro-competitive effects of trade", authors' version dated July 2017, <https://economics.mit.edu/sites/default/files/publications/ACDR_17-07-21.pdf>: Section 3.1 (sales and profits (6) and (7)), Section 3.2 (cut-off $z^*_{ij}$, equations (8)–(13), the constants $\chi$, $\pi$ and $\zeta \in (0, 1)$, footnote 9 for the conditions $b_i < z^*_{ij}$ and $\chi$ finite, and the measures of firms and wages), Section 3.3 (gravity equation (16)). Published in *Review of Economic Studies* 86(1):46–80, 2019, <https://doi.org/10.1093/restud/rdx075> (not read; unverified).
