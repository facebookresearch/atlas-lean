# Matsui–Matsui: deciding positive Banzhaf or Shapley–Shubik power is NP-complete

In weighted majority games, deciding whether a given player has positive raw Banzhaf or Shapley–Shubik power, or whether the first player has strictly more power than the second, is NP-complete; so computing either index is NP-hard, and deciding that a player is a dummy is coNP-complete.

**Theorem (Matsui and Matsui, 2001).** A *weighted majority game* is a tuple $G = (q; w_1, \dots, w_n)$ of nonnegative integers, written in binary, with $\frac{1}{2} \sum_{i=1}^{n} w_i < q \le \sum_{i=1}^{n} w_i$; a coalition $S \subseteq \{1, \dots, n\}$ is winning if $\sum_{i \in S} w_i \ge q$ and losing otherwise. Player $i$ is a *swing* for a coalition $S \not\ni i$ if $S$ is losing and $S \cup \{i\}$ is winning. The *raw Banzhaf index* $\beta_i$ is the number of coalitions for which $i$ is a swing, and the (normalized) *Banzhaf index* is $\beta_i / \sum_{j} \beta_j$; the denominator is positive, since the empty coalition loses (as $q > 0$) and the grand coalition wins. The *raw Shapley–Shubik index* $\varphi_i$ is the number of orderings of the players in which $i$ is the pivot, that is, the players before $i$ form a losing coalition and together with $i$ a winning one, and the *Shapley–Shubik index* is $\varphi_i / n!$. On instances whose weights are sorted, $w_1 \ge w_2 \ge \dots \ge w_n$, each of the following problems is $\mathrm{NP}$-complete:

- (BZ1) is $\beta_n > 0$?
- (BZ2) is $\beta_1 > \beta_2$?
- (SS1) is $\varphi_n > 0$?
- (SS2) is $\varphi_1 > \varphi_2$?

Consequently computing the Banzhaf index and computing the Shapley–Shubik index of a weighted majority game are $\mathrm{NP}$-hard. Since $\beta_n > 0$ and $\varphi_n > 0$ both hold exactly when some coalition $S \not\ni n$ satisfies $\sum_{i \in S} w_i < q \le \sum_{i \in S} w_i + w_n$, the complementary problem, whether player $n$ is a *dummy* (its raw Banzhaf and raw Shapley–Shubik indices are both $0$), is $\mathrm{coNP}$-complete.

## Expansion

Membership in $\mathrm{NP}$ of BZ1 and SS1: a coalition for which player $n$ is a swing, or an ordering in which $n$ is the pivot, is a certificate checkable in polynomial time. For BZ2 and SS2 the certificate is a single coalition (or ordering) singled out by the involution that exchanges the roles of players $1$ and $2$: because $w_1 \ge w_2$, it maps the coalitions (or orderings) in which player $2$ is decisive to ones in which player $1$ is decisive, so a strict inequality is witnessed by one coalition (or ordering) at which only player $1$ is decisive. Hardness reduces the partition problem (KP): given positive integers $a_1, \dots, a_k$ with $\frac{1}{2} \sum_i a_i$ an integer, is there $S$ with $\sum_{i \in S} a_i = \frac{1}{2} \sum_i a_i$? For BZ1 and SS1 take $n = k + 1$, $w_i = a_i$ for $i \le k$, $w_n = 1$ and $q = \frac{1}{2} \sum_i a_i + 1$; then player $n$ is a swing for $S$ exactly when $\sum_{i \in S} a_i = q - 1$, by integrality of the weights. BZ2 and SS2 use a game with $k + 2$ players and quota $\frac{3}{2} \sum_i a_i + 1$. The $\mathrm{coNP}$-completeness of the dummy question is the complement of BZ1, since a polynomial-time many-one reduction from KP to BZ1 is also one from the complement of KP to the complement of BZ1. The source also recalls the pseudo-polynomial algorithm of Lucas, Maceli, Hilliard and Housman that computes both indices in time polynomial in $n$ and $\sum_i w_i$.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted majority games with the strict-majority quota condition, swings, pivots and the raw and normalized indices.
- The $\mathrm{NP}$-completeness of the partition problem and the closure of many-one reductions under complementation.
- The exchange argument comparing the decisive coalitions of two players with $w_1 \ge w_2$, and the $(k + 2)$-player construction for BZ2 and SS2.

## Depends on

- [Weighted voting game](weighted-game.md)
- [Shapley–Shubik power in a weighted voting game](shapley-formula-weighted-game.md)
- [Positive power from a coalition witness](shapley-formula-weighted-game-pos-iff-ex.md)

## Proof depends on

- [Weighted voting game](weighted-game.md)
- [Shapley–Shubik power in a weighted voting game](shapley-formula-weighted-game.md)
- [Positive power from a coalition witness](shapley-formula-weighted-game-pos-iff-ex.md)
- [PARTITION is NP-complete](../../../TheoryOfComputation/np-completeness/number-and-packing-problems/partition-problem/partition-np-complete.md)
- [Conditional NP-hardness of SS1](../../../TheoryOfComputation/np-completeness/number-and-packing-problems/shapley-shubik-voting-power/ss1-dec-np-hard-of-is-poly-time.md)

## Sources

- Yasuko Matsui and Tomomi Matsui, "NP-completeness for calculating power indices of weighted majority games", *Theoretical Computer Science* 263(1–2), 2001, 305–310, [https://doi.org/10.1016/S0304-3975%2800%2900251-6](https://doi.org/10.1016/S0304-3975%2800%2900251-6) (main theorems).
- Yasuko Matsui and Tomomi Matsui, "NP-completeness for calculating power indices of weighted majority games", Mathematical Engineering Technical Reports METR 98-01, Department of Mathematical Engineering and Information Physics, University of Tokyo, 1998, [https://www.keisu.t.u-tokyo.ac.jp/data/1998/METR98-01.pdf](https://www.keisu.t.u-tokyo.ac.jp/data/1998/METR98-01.pdf) (Section 2 for the definitions; Section 3, Theorem 1 for BZ1, Corollary 1 and Theorem 2 for BZ2; Section 4, Theorem 3 for SS1, Corollary 2 and Theorem 4 for SS2; numbering may differ in the journal version).
