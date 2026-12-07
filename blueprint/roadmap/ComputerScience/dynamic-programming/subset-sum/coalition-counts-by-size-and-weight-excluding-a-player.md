# Coalition counts by size and weight excluding a player

Let $N = \{1, \dots, n\}$ be a finite set of players with nonnegative integer weights
$w_1, \dots, w_n$, and write $w(S) = \sum_{j \in S} w_j$ for a coalition $S \subseteq N$, so that
$w(\emptyset) = 0$. For a player $i \in N$, the *coalition counts of the other players by size and
weight* are the natural numbers

$$
H_i(x, c) = \#\{S \subseteq N \setminus \{i\} : |S| = c,\ w(S) = x\} \qquad (x, c \in \mathbb{N}).
$$

Every coalition of the players other than $i$ is counted exactly once, under its own size and
weight; players are counted individually, so two players with equal weights give two different
coalitions of size one. In particular $H_i(0, 0) = 1$ (the empty coalition), $H_i(x, c) = 0$
whenever $c \ge n$ or $x > w(N \setminus \{i\})$, and summing over all $x$ and $c$ gives
$2^{n-1}$. A weight $x$ is the weight of some coalition of the others exactly when
$H_i(x, c) > 0$ for some $c$.

**Example.** For the weights $(w_1, w_2, w_3) = (2, 1, 1)$, the nonzero counts are
$H_1(0, 0) = 1$, $H_1(1, 1) = 2$, $H_1(2, 2) = 1$ for player $1$, and
$H_2(0, 0) = H_2(1, 1) = H_2(2, 1) = H_2(3, 2) = 1$ for player $2$ (and the same for player $3$).

## Sources

- [Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*](https://real.mtak.hu/138847/1/157620-20published.pdf), Operations Research and Decisions 31(2) (2021), §3, Theorem 2 (p. 129) and proof of Theorem 4 (p. 132): counts by size and weight, including counts excluding one player.
- [T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted majority games*](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf), Journal of the Operations Research Society of Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79), for nonnegative integer weights and counts excluding one player.
