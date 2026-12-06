# Include–exclude recurrence for coalition counts by size and weight

Let $N = \{1, \dots, n\}$ be a finite set of players with nonnegative integer weights
$w_1, \dots, w_n$, let $i \in N$, and list the other players in any order as
$j_1, \dots, j_{n-1}$, with weights $a_k = w_{j_k}$. Define tables
$H^{(0)}, \dots, H^{(n-1)} \colon \mathbb{N} \times \mathbb{N} \to \mathbb{N}$ by the boundary condition

$$
H^{(0)}(x, c) = \begin{cases} 1 & \text{if } (x, c) = (0, 0), \\ 0 & \text{otherwise,} \end{cases}
$$

and, for $k = 1, \dots, n - 1$, by excluding or including player $j_k$:

$$
H^{(k)}(x, c) = \begin{cases} H^{(k-1)}(x, c) + H^{(k-1)}(x - a_k,\, c - 1) & \text{if } x \ge a_k \text{ and } c \ge 1, \\ H^{(k-1)}(x, c) & \text{otherwise.} \end{cases}
$$

Then:

1. For every $k$, $H^{(k)}(x, c)$ is the number of coalitions $S \subseteq \{j_1, \dots, j_k\}$ with
   $|S| = c$ and $w(S) = x$. In particular $H^{(n-1)} = H_i$, the
   [coalition counts of the players other than $i$](coalition-counts-by-size-and-weight-excluding-a-player.md),
   whatever order of the other players is used.
2. (Truncation.) For every bound $B \in \mathbb{N}$, the entries of $H^{(k)}$ with $x \le B$ are
   determined by the entries of $H^{(k-1)}$ with $x \le B$. Hence the entries $H_i(x, c)$ with
   $x \le B$ are obtained by computing, at every step, only the entries with $x \le B$.

**Examples.** For the weights $4, 2, 1$ processed in this order, the nonzero entries of the final
table are $(x, c) = (0, 0), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (6, 2), (7, 3)$, each equal to $1$.
For the weights $(1, 1, 1)$ and any player $i$, the two other players have weight $1$, so
$H_i(0, 0) = 1$, $H_i(1, 1) = 2$, $H_i(2, 2) = 1$, since the two singleton coalitions have distinct players.

## Proof sketch

Induct on the number of processed players. Partition the counted subsets into those omitting the last player and those containing that player. Deleting the last player from the latter gives a bijection to subsets of size one less and weight less by that player's weight. The two cases are disjoint even when that weight is zero. No retained entry uses a weight greater than its own.

## Depends on

- [Coalition counts by size and weight excluding a player](coalition-counts-by-size-and-weight-excluding-a-player.md)

## Sources

- [Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*](https://real.mtak.hu/138847/1/157620-20published.pdf), Operations Research and Decisions 31(2) (2021), §3, Theorem 2 and Example 3 (p. 129): the include–exclude recurrence for positive integer weights. The initial table counts the empty subset once; for positive weights no nonempty subset has weight zero.
- [T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted majority games*](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf), Journal of the Operations Research Society of Japan 43(1) (2000), §5.2 (pp. 78–79): the corresponding update by equal-weight classes and truncation below the quota, with the nonnegative weights of §2.
