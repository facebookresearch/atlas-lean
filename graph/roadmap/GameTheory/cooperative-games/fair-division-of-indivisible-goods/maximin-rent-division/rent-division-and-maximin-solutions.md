# Rent division and maximin solutions

A *rent division instance* has $n$ players and $n$ rooms, where $n$ is a nonnegative integer. The total rent $R$ and the values $v_{ij}$ of player $i$ for room $j$ are nonnegative real numbers, with $\sum_j v_{ij} = R$ for every player $i$.

A *solution* $(\sigma,p)$ consists of a bijection $\sigma$ from players to rooms and a real price $p_j$ for each room $j$. Prices may be negative and must satisfy $\sum_j p_j = R$. Player $i$'s utility for room $j$ at its price is $v_{ij} - p_j$. The solution is *envy-free* if, for every player $i$ and room $j$, the assigned room gives $i$ at least as much utility as room $j$:

$$
v_{i\sigma(i)} - p_{\sigma(i)} \ge v_{ij} - p_j.
$$

Among envy-free solutions, a *maximin solution* gives the worst-off player the highest possible utility. That is, $(\sigma,p)$ is maximin exactly when it is envy-free and, for every envy-free solution $(\tau,q)$ of the same instance,

$$
\min_i \bigl(v_{i\sigma(i)} - p_{\sigma(i)}\bigr) \ge \min_i \bigl(v_{i\tau(i)} - q_{\tau(i)}\bigr).
$$

For $n = 0$, the conditions on individual players are vacuous, the price constraint becomes $0 = R$, and the minimum over no players is taken to be $0$.

## Sources

- K. Gal, M. Mash, A. D. Procaccia and Y. Zick, "Which Is the Fairest (Rent Division) of Them All?", [extended abstract](https://www.ijcai.org/proceedings/2017/0678.pdf) in *Proceedings of the 26th International Joint Conference on Artificial Intelligence* (IJCAI 2017). Section 1 (p. 4841) describes the model, utility, envy-freeness and the three-room example. Section 2 (p. 4842) defines the maximin objective, and footnote 3 allows negative prices. The nonnegativity assumptions on rent and values and the convention for the empty minimum belong to the formulation here; the extended abstract does not state them.
- Section 2 of the extended abstract (p. 4842) credits the maximin solution to A. Alkan, G. Demange and D. Gale, "Fair allocation of indivisible goods and criteria of justice", *Econometrica* 59(4) (1991), 1023–1039 (not read; unverified).
- Journal version: Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, "Which Is the Fairest (Rent Division) of Them All?", *Journal of the ACM* 64(6), Article 39 (2017), <https://doi.org/10.1145/3131361> (not read; unverified).
