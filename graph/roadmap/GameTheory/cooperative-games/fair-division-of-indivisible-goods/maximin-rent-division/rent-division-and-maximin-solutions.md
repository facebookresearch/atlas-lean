# Rent division and maximin solutions

A *rent division instance* has $n$ players, $n$ rooms, a total rent $R \ge 0$, and values $v_{ij} \ge 0$ of player $i$ for room $j$ with $\sum_j v_{ij} = R$ for every player $i$. A *solution* is a bijection $\sigma$ from players to rooms together with prices $p = (p_1, \dots, p_n) \in \mathbb{R}^n$ for the rooms, possibly negative, with $\sum_j p_j = R$. Player $i$'s utility for room $j$ at price $p_j$ is $v_{ij} - p_j$. A solution $(\sigma, p)$ is *envy-free* if $v_{i\sigma(i)} - p_{\sigma(i)} \ge v_{ij} - p_j$ for all players $i$ and rooms $j$. A *maximin solution* is an envy-free solution that maximizes $\min_i \bigl(v_{i\sigma(i)} - p_{\sigma(i)}\bigr)$ among all envy-free solutions.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, "Which Is the Fairest (Rent Division) of Them All?", *Journal of the ACM* 64(6), Article 39 (2017), <https://doi.org/10.1145/3131361>; extended abstract in *Proceedings of the 26th International Joint Conference on Artificial Intelligence* (IJCAI 2017), <https://www.ijcai.org/proceedings/2017/0678.pdf>. Section 2 (the model, with prices $p \in \mathbb{R}^n$ possibly negative), footnote 3 (prices are unconstrained throughout) and Section 1 (the three-room example and the maximin solution, which the source credits to A. Alkan, G. Demange and D. Gale, "Fair allocation of indivisible goods and criteria of justice", *Econometrica* 59(4) (1991), 1023–1039).
