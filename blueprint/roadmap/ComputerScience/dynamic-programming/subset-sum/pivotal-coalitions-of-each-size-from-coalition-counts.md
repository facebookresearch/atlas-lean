# Pivotal coalitions of each size from the coalition counts

Let $N = \{1, \dots, n\}$ ($n \ge 1$) be a set of players with nonnegative integer weights
$w_1, \dots, w_n$ of total $W = w(N)$, where $w(S) = \sum_{j \in S} w_j$, and let $q$ be an integer
quota with $W/2 < q \le W$. In the weighted majority game $[q; w_1, \dots, w_n]$ a coalition $S$ is
winning when $w(S) \ge q$ and losing otherwise. Player $i$ is *critical* for a coalition $S$ when
$i \in S$, $S$ is winning and $S \setminus \{i\}$ is losing. For $c = 1, \dots, n$ let $\eta_i(c)$ be the
number of coalitions of size $c$ for which $i$ is critical. Then

$$
\eta_i(c) = \sum_{x = \max(0,\, q - w_i)}^{q - 1} H_i(x, c - 1),
$$

where $H_i$ are the
[coalition counts of the players other than $i$](coalition-counts-by-size-and-weight-excluding-a-player.md).
Indeed $S \mapsto S \setminus \{i\}$ is a bijection from the coalitions of size $c$ for which $i$ is
critical onto the coalitions $T \subseteq N \setminus \{i\}$ of size $c - 1$ with
$q - w_i \le w(T) \le q - 1$. Only entries $H_i(x, c')$ with $x \le q - 1$ occur.

**Examples.** In $[6; 4, 3, 1, 1, 1]$:
$(\eta_1(c))_{c=1}^{5} = (0, 1, 6, 4, 0)$, $(\eta_2(c))_{c=1}^{5} = (0, 1, 3, 1, 0)$ and
$(\eta_j(c))_{c=1}^{5} = (0, 0, 2, 1, 0)$ for $j = 3, 4, 5$.
In $[3; 2, 1, 1]$: $(\eta_1(c))_{c=1}^{3} = (0, 2, 1)$ and $(\eta_j(c))_{c=1}^{3} = (0, 1, 0)$ for $j = 2, 3$.
In $[2; 1, 1, 1]$: $(\eta_j(c))_{c=1}^{3} = (0, 2, 0)$ for every $j$.

## Expansion

Statement prerequisites:

- [Coalition counts by size and weight excluding a player](coalition-counts-by-size-and-weight-excluding-a-player.md)

## Sources

- [Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*](https://real.mtak.hu/138847/1/157620-20published.pdf), Operations Research and Decisions 31(2) (2021), §2, Definition 1 (p. 125), Example 1 (pp. 127–128), and the proof of Theorem 4 (p. 132): critical coalitions grouped by size and weight.
- [T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted majority games*](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf), Journal of the Operations Research Society of Japan 43(1) (2000), §§2–3.1 (pp. 72–73), for the quota and nonnegative-weight conventions.
