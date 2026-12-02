# Rent division and maximin solutions

A *rent division instance* has $n$ players, $n$ rooms, a total rent $R \ge 0$, and values $v_{ij} \ge 0$ of player $i$ for room $j$ with $\sum_j v_{ij} = R$ for every player $i$. A *solution* is a bijection $\sigma$ from players to rooms together with prices $p_1, \dots, p_n$ for the rooms with $\sum_j p_j = R$. Player $i$'s utility for room $j$ at price $p_j$ is $v_{ij} - p_j$. A solution $(\sigma, p)$ is *envy-free* if $v_{i\sigma(i)} - p_{\sigma(i)} \ge v_{ij} - p_j$ for all players $i$ and rooms $j$. A *maximin solution* is an envy-free solution that maximizes $\min_i \bigl(v_{i\sigma(i)} - p_{\sigma(i)}\bigr)$ among all envy-free solutions.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, "Which Is the Fairest (Rent Division) of Them All?", *Proceedings of the 26th International Joint Conference on Artificial Intelligence* (IJCAI 2017), <https://www.ijcai.org/proceedings/2017/0678.pdf>, extended abstract of the paper of the same title in *Journal of the ACM* (2017), <https://doi.org/10.1145/3131361>; only the IJCAI extended abstract was read. Section 1 (model, quasi-linear utilities, envy-freeness, the three-room example) and Section 2 (the maximin solution). The extended abstract states no theorem; the existence and computability results it summarizes are proved in the full version, which was not obtained.
