# Coalition counts by size and weight excluding a player

Let $N = \{1, \dots, n\}$ be a finite set of players with nonnegative integer weights
$w_1, \dots, w_n$, and write $w(S) = \sum_{j \in S} w_j$ for a coalition $S \subseteq N$, so that
$w(\emptyset) = 0$. For a player $i \in N$, the *coalition counts of the other players by size and
weight* are the natural numbers

$$
H_i(x, c) = \#\{S \subseteq N \setminus \{i\} : |S| = c,\ w(S) = x\} \qquad (x, c \in \mathbb{N}).
$$

Its counting properties, with an example, are stated in [Coalition Count Spec](coalition-count-spec.md).

## Sources

- [Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*](https://real.mtak.hu/138847/1/157620-20published.pdf), Operations Research and Decisions 31(2) (2021), §3, Theorem 2 (p. 129) and proof of Theorem 4 (p. 132): counts by size and weight, including counts excluding one player.
- [T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted majority games*](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf), Journal of the Operations Research Society of Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79), for nonnegative integer weights and counts excluding one player.
