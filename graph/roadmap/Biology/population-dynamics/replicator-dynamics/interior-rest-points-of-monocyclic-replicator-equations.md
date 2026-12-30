# Interior rest points of monocyclic replicator equations and mixed strategies

Let $n \ge 2$. A real $n \times n$ matrix $A = (a_{ij})$ is called *monocyclic* if, with indices modulo $n$, $a_{ii} = 0$ for all $i$, $a_{ij} > 0$ for $i = j + 1$, and $a_{ij} \le 0$ otherwise. Let $A$ be monocyclic and $S_n = \{x \in \mathbb R^n : x_i \ge 0, \ \sum_i x_i = 1\}$, and consider the replicator equation of $A$ on $S_n$.

1. Every [rest point](is-rest-point.md) $b$ on the boundary of $S_n$ satisfies $b \cdot Ab \le 0$.
2. Let $z$ be a rest point in the interior of $S_n$. If $z \cdot Az > 0$, then there is a $p$ in the interior of $S_n$ with $\sum_i p_i a_{ij} > 0$ for all $j$.
3. Let $z$ be a rest point in the interior of $S_n$. If $z \cdot Az \le 0$, then there is a $p \in S_n$ with $\sum_i p_i a_{ij} \le 0$ for all $j$.

## Depends on

- [Rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Rest points equalize fitness on their support](is-rest-point-iff-eq-mean-fitness-on-sup.md)
- [Rest points in the interior are equalizers](is-rest-point-iff.md)
- [Von Neumann's minimax theorem](../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Expansion

A good expansion compares a mixed strategy $y$ with the multiples of $z$, in the row after the index at which $y_i / z_i$ is largest or smallest.

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Theorem 6 (not read; unverified), for monocyclic matrices.

The statements given here and their proofs are derived here.
