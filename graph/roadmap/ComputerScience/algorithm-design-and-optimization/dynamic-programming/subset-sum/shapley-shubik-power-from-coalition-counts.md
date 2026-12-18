# Exact Shapley–Shubik power from the coalition counts

Let $N = \{1, \dots, n\}$ ($n \ge 1$) be a set of players with nonnegative integer weights
$w_1, \dots, w_n$ of total $W = w(N)$, where $w(S) = \sum_{j \in S} w_j$, and let $q$ be an integer
quota with $W/2 < q \le W$ (so $q \ge 1$). The weighted majority game $[q; w_1, \dots, w_n]$ is the
[cooperative game](../../../../GameTheory/cooperative-games/shapley-value/coop-game.md) $v$ with $v(S) = 1$ if $w(S) \ge q$ and $v(S) = 0$ otherwise.
For an order $\sigma = (\sigma_1, \dots, \sigma_n)$ of $N$, player $\sigma_k$ is the *pivot* of $\sigma$
when $w(\{\sigma_1, \dots, \sigma_{k-1}\}) < q \le w(\{\sigma_1, \dots, \sigma_k\})$. The
*Shapley–Shubik power* $\varphi_i$ of player $i$ is the number $P_i$ of orders of $N$ of which $i$ is
the pivot, divided by $n!$. Then

$$
P_i = \sum_{c=1}^{n} (c - 1)!\,(n - c)!\,\eta_i(c) = \sum_{s=0}^{n-1} s!\,(n - 1 - s)! \sum_{x = \max(0,\, q - w_i)}^{q - 1} H_i(x, s),
$$

where $\eta_i(c)$ is the number of
[coalitions of size $c$ for which $i$ is critical](pivotal-coalitions-of-each-size-from-coalition-counts.md) and $H_i$ are the
[coalition counts of the players other than $i$](coalition-counts-by-size-and-weight-excluding-a-player.md); hence

$$
\varphi_i = \frac{P_i}{n!} = \sum_{c=1}^{n} \frac{\eta_i(c)}{c \binom{n}{c}},
$$

an exact rational number whose denominator divides $n!$, and $\varphi_i$ is the payoff of player $i$
under [Shapley's formula](../../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md) for $v$. The term $s = 0$ of the second sum, from
the orders in which $i$ comes first, is $(n - 1)!$ when $w_i \ge q$ and $0$ otherwise. Since
$P_1 + \dots + P_n = n!$ (every order has exactly one pivot, as $w(\emptyset) < q \le w(N)$), the
powers sum to $1$.

**Examples.** In $[3; 2, 1, 1]$: $(P_1, P_2, P_3) = (4, 1, 1)$ out of $3! = 6$ orders, so
$\varphi = (2/3, 1/6, 1/6)$. In $[2; 1, 1, 1]$: $P_j = 2$ and $\varphi_j = 1/3$ for every $j$, as the
binomial form of the counts gives ($H_j(1, 1) = 2$, so $P_j = 1! \cdot 1! \cdot 2$). In
$[6; 4, 3, 1, 1, 1]$: $(P_1, \dots, P_5) = (54, 24, 14, 14, 14)$ out of $5! = 120$, so
$\varphi = (9/20, 1/5, 7/60, 7/60, 7/60)$.

## Computing the answer

Fill the [prefix recurrence](include-exclude-recurrence-for-coalition-counts.md) for the other players, retaining weights strictly below the quota. Substituting its final entries for $H_i$ in the displayed sum returns the exact power. This is an arithmetic correctness statement, not a bit-time bound.

## Proof sketch

Fix player $i$ and a predecessor coalition $T$ of size $s$. Exactly $s!(n-1-s)!$ orders put the members of $T$ before $i$ and all other players after $i$. These orders contribute precisely when $T$ loses but adding $i$ wins. Group the predecessors by size and weight, then use the recurrence invariant to replace their counts by the final table entries. Divide by $n!$ because orders are uniform.

## Depends on

- [Coalition counts by size and weight excluding a player](coalition-counts-by-size-and-weight-excluding-a-player.md)
- [Pivotal coalitions of each size from the coalition counts](pivotal-coalitions-of-each-size-from-coalition-counts.md)
- [Cooperative game with transferable utility](../../../../GameTheory/cooperative-games/shapley-value/coop-game.md)
- [Shapley's formula](../../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md)

## Proof depends on

- [Include–exclude recurrence for coalition counts by size and weight](include-exclude-recurrence-for-coalition-counts.md)
- [Shapley weight](../../../../GameTheory/cooperative-games/shapley-value/shapley-weight.md)

## Sources

- [T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted majority games*](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf), Journal of the Operations Research Society of Japan 43(1) (2000), §§2–3.1 (pp. 72–73) and §5.2 (pp. 78–79): pivot probability, factorial weights and the counting algorithm. The permutation formula includes the empty predecessor set.
- [Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*](https://real.mtak.hu/138847/1/157620-20published.pdf), Operations Research and Decisions 31(2) (2021), §2, Definition 1 L (p. 127), Example 1 (pp. 127–128) and Theorem 4 (p. 132).
